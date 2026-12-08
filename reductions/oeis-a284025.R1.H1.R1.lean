import OMAReductions.R_oeis_a284025_R1

-- Credit: @teamwong111
-- The axis and diagonal reflections are from the parent reduction.
-- Checkerboard stuttering uses the idempotence argument of the Rule 782 Core proof
-- in proofs/oeis-a284027.R1.H1.lean.
namespace OMA.R_oeis_a284025_R1_H1_R1

open OMA.S_oeis_a284025

private theorem reflectY (t : ℕ) (x y : ℤ) :
    cell 782 t x (-y) = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -y + 1 = -(y - 1) by ring,
      show -y - 1 = -(y + 1) by ring, ih]
    congr 1
    ring

private theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

private theorem firewall_evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat + 2 *
      ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
        (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) := rfl

private theorem firewall_idempotent (c e w n s : Bool) :
    let update := fun c e w n s : Bool =>
      (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

private theorem firewall_isolated (c : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (false.toNat + false.toNat + false.toNat + false.toNat)) = c := by
  cases c <;> rfl

private theorem firewall_paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [firewall_evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), firewall_isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [firewall_evolve (t + 1), he, hw, hn, hs, firewall_evolve t i j]
    exact firewall_idempotent (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1))

private theorem absolute_coords (t : ℕ) (x y : ℤ) :
    cell 782 t x y = cell 782 t (x.natAbs : ℤ) (y.natAbs : ℤ) := by
  have rx (u v : ℤ) : cell 782 t (-u) v = cell 782 t u v := by
    rw [swapCoordinates t v (-u), reflectY, swapCoordinates]
  simp only [Int.natCast_natAbs]
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy <;>
    simp [abs_of_nonneg, abs_of_neg, hx, hy, rx, reflectY]

private theorem finite_cone (f : ℕ → ℕ → ℕ → Bool)
    (h0 : ∀ i j : Fin 35, cell 782 0 (i : ℤ) (j : ℤ) = f 0 i j)
    (hs : ∀ t : Fin 28, ∀ i j : Fin (34 - t.val),
      let x : ℤ := (i : ℤ)
      let y : ℤ := (j : ℤ)
      f (t.val + 1) i j = (782 : ℕ).testBit ((f t.val i j).toNat + 2 *
        ((f t.val (x + 1).natAbs j).toNat + (f t.val (x - 1).natAbs j).toNat +
         (f t.val i (y + 1).natAbs).toNat + (f t.val i (y - 1).natAbs).toNat)))
    (t : ℕ) (ht : t ≤ 28) (x y : ℕ) (hx : x + t ≤ 34) (hy : y + t ≤ 34) :
    cell 782 t (x : ℤ) (y : ℤ) = f t x y := by
  induction t generalizing x y with
  | zero => exact h0 ⟨x, by omega⟩ ⟨y, by omega⟩
  | succ t ih =>
    have prev (u v : ℤ) (hu : u.natAbs + t ≤ 34) (hv : v.natAbs + t ≤ 34) :
        cell 782 t u v = f t u.natAbs v.natAbs := by
      rw [absolute_coords t u v]; exact ih (by omega) _ _ hu hv
    have shift (u : ℕ) (d : ℤ) (hd : d.natAbs ≤ 1) (hu : u + t + 1 ≤ 34) :
        ((u : ℤ) + d).natAbs + t ≤ 34 := by
      have h := Int.natAbs_add_le (u : ℤ) d
      simp only [Int.natAbs_natCast] at h
      omega
    have sub (u : ℕ) (hu : u + t + 1 ≤ 34) : ((u : ℤ)-1).natAbs + t ≤ 34 :=
      by simpa only [sub_eq_add_neg] using shift u (-1) (by decide) hu
    have st := hs ⟨t, by omega⟩ ⟨x, by change x < 34-t; omega⟩ ⟨y, by change y < 34-t; omega⟩
    dsimp only at st
    rw [cell, st]
    dsimp only
    rw [prev x y (by simp; omega) (by simp; omega),
      prev ((x : ℤ)+1) y (shift x 1 (by decide) hx) (by simp; omega),
      prev ((x : ℤ)-1) y (sub x hx) (by simp; omega),
      prev x ((y : ℤ)+1) (by simp; omega) (shift y 1 (by decide) hy),
      prev x ((y : ℤ)-1) (by simp; omega) (sub y hy)]
    all_goals rfl

-- Each natural encodes one reflected quadrant in row-major order with stride 36.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem initial_window :
    (∀ t : ℕ, 22 ≤ t → t < 28 → cell 782 t 2 1 = true) ∧
    cell 782 28 2 0 = false ∧
    cell 782 28 3 0 = false ∧
    cell 782 28 4 0 = false ∧
    cell 782 28 5 0 = false ∧
    cell 782 28 6 0 = false ∧
    cell 782 28 2 1 = true ∧
    cell 782 28 4 1 = true ∧
    cell 782 28 2 2 = false ∧
    cell 782 28 3 1 = false ∧
    cell 782 28 3 2 = false ∧
    cell 782 28 3 3 = false ∧
    cell 782 28 4 2 = false ∧
    cell 782 28 5 2 = true ∧
    cell 782 28 6 1 = true ∧
    cell 782 28 5 1 = false := by
  let frames : Array ℕ := #[
    1,
    68719476739,
    4722366482938364690439,
    324518553672593826232039834124301,
    22300745198855141695203589732397531694891033,
    1532495540932791093954263415128584209896434545121558587,
    105312291670089682238940021758418818226589902763766348166864044159,
    7237005577648199088984988105300501789001406115139735177449190910740209336535,
    497323236417023647732925134944137271019058645355684662245977787341044452324631449174423,
    34175792576226531027556944230756523464881052841421956131991904179655892842913736753261312017957821,
    2348542582808009020467696420762533118175060706678079875466301450163117258633331739539686567407892422367119341,
    161390617387477414601953151104162087383321260697518698148187382062344770968169676035298728896463950182864644479375117669,
    11090678776644650055698785608591514131622026876168635141791767202539429763598728982019956603384017889273813439854040066344896960805,
    762145642200262327194258930112298341696140608171652533253431484340872632236070807641195313537139938745821348927190208331997771815181518650253,
    52374249727100415562455660191541778403331865630555373802675756720454833423268518845436527676250509632018333392885990208452890798437959493810357937405849,
    3599131035791679855430494198478230732531038555177697833701368914008180101902612189695299254360857409861648319179377573426193305894321594002813016573446225179760411,
    247330401476703665096241826625351345963689324435878532563673708165976145905342265238403082362111664988471554277914544504880521768704234541343942007813164689428010910231926303,
    16996415770878538362489735342896242943211626255444615732010805498968303063711201276952773985557933730684771999863159480265594764132909133183449360928676231266931491350369959059004833303,
    1167984798128278391744007791027656732651804803257171283582128345910574566127858017322509746989679611648843516424626890494126647378075204344739622182379490058764797578582615353619016678176463514391,
    80263304165313852881355412567564644557521501309900296614837791917070892095905759229018481650150169267484117115997570022510578945214527333557988345368366402960998019079077624820521042741459487318327725744405,
    5515652263182250602892874075514157926199708581676392256882405752311059034040524881880340069419695227298013910448712585802317966284425712924436115289746889314560350399254704790022701511310502139384875433723252604215569,
    379032737394649724159742545625765993394889462229115044109252080716604540621247391596143585728719426465387633637568756593662054412232339496199580613767223110527117004882222317581505952043378601916843254855215967515974663820509459,
    26046931378815963495541133390717063764917412958512697294745852657219252614333116630461440948171254008719637698557698495721790508670693566569396103670918579645368969132326938225547441340569758367133912068389939223619563556035013718919053315,
    1789931494982825869413000919078634783391526794453624358571148042332970594424466284437221797032698805059355517749302039950646521211481759954325957371637256464950884938195095989264505245796996771800668752810032360467190900123180797412141660781095092225,
    123003155724926140062804226621258228404052357480440036220798077949127955424237009227663648664671589119214211924771955712103562788783594270805235315996634801109383053017739310950401179884803143961355495247992449536657677783112401682879064945178055832279077748737,
    8452712498539653408808635115862764826289263152846197827992008882652972439014124948730607944367028449739993995545888635823124527361163803481466709593242948380377114759892940460953785867813617439567303642663755895241582961060803748659495270435273960950749015085648338354179,
    580865979882586721404524829371506086251407696937154496816100765968909593590884830034555342895587616363885345144713300470059310323144597869734657395971485186227411962054820948251037609356479077814517381853790604562652344956096488652070173142307517080727300442481758528780308178468867,
    39916806192436994172783667137447532428159397604284990155388731108855876156759244266998646940637336777914453858685066847926659978957617275436950336843829901372729569237247840970297701428512121445165424734973608639905857151814040711931945579911390819203615724986213927580210368606885023720734721,
    2743062034436761147819824253786514168165739833268854305388487525010539488334417812357297827362410897605555316139700635231203749426991891044932083330840347953902754624990157421376193224725463090478292550772155861591839476837826888411847245041284553585528034190032278846097353640973979930687274801743069185]
  let f (t x y : ℕ) : Bool := (frames[t]!).testBit (x + 36*y)
  have verified := finite_cone f (by dsimp only [f, frames]; decide +kernel)
    (by dsimp only [f, frames]; decide +kernel)
  constructor
  · intro t ht ht'
    have eqn := verified t (by omega) 2 1 (by omega) (by omega)
    change cell 782 t 2 1 = _ at eqn
    rw [eqn]
    interval_cases t <;> decide +kernel
  · have single (x y : ℕ) (hx : x ≤ 6) (hy : y ≤ 6) := verified 28 (by decide) x y (by omega) (by omega)
    have s20 : cell 782 28 2 0 = f 28 2 0 := single 2 0 (by decide) (by decide)
    have s30 : cell 782 28 3 0 = f 28 3 0 := single 3 0 (by decide) (by decide)
    have s40 : cell 782 28 4 0 = f 28 4 0 := single 4 0 (by decide) (by decide)
    have s50 : cell 782 28 5 0 = f 28 5 0 := single 5 0 (by decide) (by decide)
    have s60 : cell 782 28 6 0 = f 28 6 0 := single 6 0 (by decide) (by decide)
    have s21 : cell 782 28 2 1 = f 28 2 1 := single 2 1 (by decide) (by decide)
    have s41 : cell 782 28 4 1 = f 28 4 1 := single 4 1 (by decide) (by decide)
    have s22 : cell 782 28 2 2 = f 28 2 2 := single 2 2 (by decide) (by decide)
    have s31 : cell 782 28 3 1 = f 28 3 1 := single 3 1 (by decide) (by decide)
    have s32 : cell 782 28 3 2 = f 28 3 2 := single 3 2 (by decide) (by decide)
    have s33 : cell 782 28 3 3 = f 28 3 3 := single 3 3 (by decide) (by decide)
    have s42 : cell 782 28 4 2 = f 28 4 2 := single 4 2 (by decide) (by decide)
    have s52 : cell 782 28 5 2 = f 28 5 2 := single 5 2 (by decide) (by decide)
    have s61 : cell 782 28 6 1 = f 28 6 1 := single 6 1 (by decide) (by decide)
    have s51 : cell 782 28 5 1 = f 28 5 1 := single 5 1 (by decide) (by decide)
    rw [s20, s30, s40, s50, s60, s21, s41, s22, s31, s32, s33, s42, s52, s61, s51]
    decide +kernel

private theorem pair_step (t : ℕ)
    (gate1 : t % 2 = 0 → ¬ (cell 782 t 5 3 = true ∧ cell 782 t 6 2 = true))
    (gate2 : t % 2 = 0 → ¬ (cell 782 t 7 1 = true ∧ cell 782 t 6 2 = true))
    (state : cell 782 t 2 0 = false ∧
      cell 782 t 3 0 = false ∧
      cell 782 t 4 0 = false ∧
      cell 782 t 5 0 = false ∧
      cell 782 t 6 0 = false ∧
      cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 2 2 = false ∧
      cell 782 t 3 1 = false ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 3 3 = false ∧
      cell 782 t 4 2 = false ∧
      cell 782 t 5 2 = true ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 5 1 = false) :
    cell 782 (t + 1) 2 0 = false ∧
      cell 782 (t + 1) 3 0 = false ∧
      cell 782 (t + 1) 4 0 = false ∧
      cell 782 (t + 1) 5 0 = false ∧
      cell 782 (t + 1) 6 0 = false ∧
      cell 782 (t + 1) 2 1 = true ∧
      cell 782 (t + 1) 4 1 = true ∧
      cell 782 (t + 1) 2 2 = false ∧
      cell 782 (t + 1) 3 1 = false ∧
      cell 782 (t + 1) 3 2 = false ∧
      cell 782 (t + 1) 3 3 = false ∧
      cell 782 (t + 1) 4 2 = false ∧
      cell 782 (t + 1) 5 2 = true ∧
      cell 782 (t + 1) 6 1 = true ∧
      cell 782 (t + 1) 5 1 = false := by
  obtain ⟨h20, h30, h40, h50, h60, h21, h41, h22, h31, h32, h33, h42, h52, h61, h51⟩ := state
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h20, h30, h21, reflectY t 2 1]
    cases cell 782 t 1 0 <;> rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h30, h40, h20, h31, reflectY t 3 1]
    rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h40, h50, h30, h41, reflectY t 4 1]
    rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h50, h60, h40, h51, reflectY t 5 1]
    rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h60, h50, h61, reflectY t 6 1]
    cases cell 782 t 7 0 <;> rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h21, h31, h22, h20]
    cases cell 782 t 1 1 <;> rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h41, h51, h31, h42, h40]
    rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h22, h32, swapCoordinates t 2 1, h21, swapCoordinates t 3 2]
    rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h31, h41, h21, h32, h30]
    rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h32, h42, h22, h33, h31]
    rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h33, swapCoordinates t 3 2, h32, swapCoordinates t 4 3]
    cases cell 782 t 4 3 <;> rfl
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h42, h52, h32, h41]
    cases cell 782 t 4 3 <;> rfl
  · by_cases even : t % 2 = 0
    · rw [firewall_evolve]
      norm_num only [Int.reduceAdd, Int.reduceSub]
      simp only [h52, h42, h51]
      have g := gate1 even
      cases p0 : cell 782 t 6 2 <;> cases p1 : cell 782 t 5 3 <;> first | rfl | simp [p0, p1] at g
    · rw [firewall_paired t 5 2 (by omega)]
      exact h52
  · by_cases even : t % 2 = 0
    · rw [firewall_evolve]
      norm_num only [Int.reduceAdd, Int.reduceSub]
      simp only [h61, h51, h60]
      have g := gate2 even
      cases p0 : cell 782 t 7 1 <;> cases p1 : cell 782 t 6 2 <;> first | rfl | simp [p0, p1] at g
    · rw [firewall_paired t 6 1 (by omega)]
      exact h61
  · rw [firewall_evolve]
    norm_num only [Int.reduceAdd, Int.reduceSub]
    simp only [h51, h61, h41, h52, h50]
    rfl

/-- The two exterior neighbors of the live cell at (5,2) never both turn on
at an update of that cell. -/
def H1 : Prop := ∀ t : ℕ, 28 ≤ t → t % 2 = 0 →
  ¬ (cell 782 t 5 3 = true ∧ cell 782 t 6 2 = true)

/-- The corresponding condition for (6,1), with the other exterior neighbor
on the first row above the axis. -/
def H2 : Prop := ∀ t : ℕ, 28 ≤ t → t % 2 = 0 →
  ¬ (cell 782 t 7 1 = true ∧ cell 782 t 6 2 = true)

theorem main : H1 → H2 → OMA.R_oeis_a284025_R1.H1 := by
  intro h1 h2
  obtain ⟨early, seed⟩ := initial_window
  let core (t : ℕ) : Prop :=
    cell 782 t 2 0 = false ∧
      cell 782 t 3 0 = false ∧
      cell 782 t 4 0 = false ∧
      cell 782 t 5 0 = false ∧
      cell 782 t 6 0 = false ∧
      cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 2 2 = false ∧
      cell 782 t 3 1 = false ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 3 3 = false ∧
      cell 782 t 4 2 = false ∧
      cell 782 t 5 2 = true ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 5 1 = false
  have stable (t : ℕ) (ht : 28 ≤ t) : core t := by
    induction t, ht using Nat.le_induction with
    | base => exact seed
    | succ t ht ih => exact pair_step t (h1 t ht) (h2 t ht) ih
  intro t ht
  by_cases small : t < 28
  · exact early t ht small
  · exact (stable t (by omega)).2.2.2.2.2.1

end OMA.R_oeis_a284025_R1_H1_R1
