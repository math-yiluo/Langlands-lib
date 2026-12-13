import Langlands.Shimura.Unitary.HarrisClozelRegroupTests
import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreCoset

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj
open Langlands.Global.AdelicFunctoriality
open scoped NumberField PlaceFactor
open Classical
open Filter

private theorem eventually_all_of_selections {I X : Type} [Nonempty X] {l : Filter I}
    {p : I → X → Prop} (h : ∀ f : I → X, ∀ᶠ i in l, p i (f i)) :
    ∀ᶠ i in l, ∀ x, p i x := by
  have hchoose (i : I) : ∃ x, p i x → ∀ y, p i y := by
    by_cases hi : ∀ y, p i y
    · exact ⟨Classical.arbitrary X, fun _ => hi⟩
    obtain ⟨x, hx⟩ := not_forall.mp hi
    exact ⟨x, fun H => (hx H).elim⟩
  choose f hf using hchoose
  exact (h f).mono hf

private def keepInLevel {G : Type} [Group G] (K : Subgroup G) (x : G) : K :=
  if h : x ∈ K then ⟨x, h⟩ else 1

private theorem keepInLevel_eq {G : Type} [Group G] {K : Subgroup G} {x : G} (h : x ∈ K) :
    (keepInLevel K x : G) = x := by simp [keepInLevel, h]

variable (E : Type) [Field E] [NumberField E] {F : Type} [Field F] [NumberField F] [Algebra E F]

/-- The rational prime below a finite CM place, by restriction through the real subfield. -/
def divisionPrimeBelow (w : Global.FinitePlace F) : Global.FinitePlace ℚ :=
  (w.under (𝓞 E)).under (𝓞 ℚ)

theorem divisionPrimeBelow_eq (q : Global.FinitePlace ℚ) (v : FinitePlacesAbove E q)
    (w : FinitePlacesAbove F v.1) : divisionPrimeBelow E w.1 = q := by
  rw [divisionPrimeBelow, finitePlacesAbove_under v.1 w, finitePlacesAbove_under q v]

private theorem eventually_above {p : Global.FinitePlace F → Prop}
    (hx : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ v : FinitePlacesAbove E q,
      ∀ w : FinitePlacesAbove F v.1, p w.1 := by
  apply eventually_cofinite.mpr
  refine ((eventually_cofinite.mp hx).image (divisionPrimeBelow E)).subset ?_
  intro q hq
  by_contra hn
  exact hq fun v w => by
    by_contra hw
    exact hn ⟨w.1, hw, divisionPrimeBelow_eq E q v w⟩

variable {E} [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {A : Type}
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "GQ" => divisionRationalGroup D
variable [FiniteDimensional E A]

/-- The component of a division adele after restriction of scalars to the rationals. -/
def divisionBlock (q : Global.FinitePlace ℚ) (x : AG) : PlaceGroupPoints ℚ GQ (.inr q) :=
  atPlace ℚ GQ (.inr q) (divisionRationalAdelicEquiv D x)

theorem divisionBlock_eq_iff (q : Global.FinitePlace ℚ) (x y : AG) :
    divisionBlock D q x = divisionBlock D q y ↔
      ∀ v : FinitePlacesAbove E q, ∀ w : FinitePlacesAbove F v.1,
        atPlace F Gd (.inr w.1) x = atPlace F Gd (.inr w.1) y := by
  unfold divisionBlock
  rw [← (placeFactorsEquiv D q).injective.eq_iff, funext_iff]
  refine forall_congr' fun v => ?_
  rw [← (finiteDivisionFactors (F := F) (A := A) v.1).injective.eq_iff, funext_iff]
  exact forall_congr' fun w => by rw [finiteDivisionFactors_atPlace, finiteDivisionFactors_atPlace]

variable (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w))
  (V : ∀ j, Subgroup (PlaceGroupPoints ℚ GQ j))

/-- The two families agree outside a single finite set, uniformly in the adele. -/
theorem eventually_divisionBlock_mem_iff (hU : IsUniformlyIntegral F Gd U)
    (hu : ∀ x : AG, ∀ᶠ w : Global.FinitePlace F in cofinite, atPlace F Gd (.inr w) x ∈ U (.inr w))
    (hV : IsUniformlyIntegral ℚ GQ V)
    (hv : ∀ y : AdelicGroupPoints ℚ GQ, ∀ᶠ q : Global.FinitePlace ℚ in cofinite,
      atPlace ℚ GQ (.inr q) y ∈ V (.inr q)) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ x : AG, divisionBlock D q x ∈ V (.inr q) ↔
      ∀ v : FinitePlacesAbove E q, ∀ w : FinitePlacesAbove F v.1,
        atPlace F Gd (.inr w.1) x ∈ U (.inr w.1) := by
  apply eventually_all_of_selections
  intro X
  let k : ∀ j, V j := fun j => match j with
    | .inl _ => 1
    | .inr q => keepInLevel _ (divisionBlock D q (X q))
  let x := (divisionRationalAdelicEquiv D).symm (hV.compactProductLift.lift k)
  let l : ∀ i, U i := fun i => match i with
    | .inl _ => 1
    | .inr w => keepInLevel _ (atPlace F Gd (.inr w) (X (divisionPrimeBelow E w)))
  let y := hU.compactProductLift.lift l
  filter_upwards [eventually_above E (hu x), hv (divisionRationalAdelicEquiv D y)]
    with q hq hq'
  constructor
  · intro hm v w
    have he : divisionBlock D q x = divisionBlock D q (X q) := by
      unfold divisionBlock x
      rw [ContinuousMulEquiv.apply_symm_apply]
      refine (hV.compactProductLift.eval_lift k (.inr q)).trans ?_
      exact keepInLevel_eq hm
    rw [← (divisionBlock_eq_iff D q x (X q)).mp he v w]
    exact hq v w
  · intro hm
    have he : divisionBlock D q y = divisionBlock D q (X q) := by
      apply (divisionBlock_eq_iff D q y (X q)).mpr
      intro v w
      unfold y
      refine (hU.compactProductLift.eval_lift l (.inr w.1)).trans ?_
      change (keepInLevel (U (.inr w.1)) (atPlace F Gd (.inr w.1)
        (X (divisionPrimeBelow E w.1))) : PlaceGroupPoints F Gd (.inr w.1)) = _
      rw [divisionPrimeBelow_eq E q v w]
      exact keepInLevel_eq (hm v w)
    rw [← he]
    exact hq'

/-- Enlarge the selected rational primes once to make the good rational levels
compatible with an integral system over the CM field. -/
theorem exists_compatibleDivisionLevels (hU : IsUniformlyIntegral F Gd U)
    (hu : ∀ x : AG, ∀ᶠ w : Global.FinitePlace F in cofinite, atPlace F Gd (.inr w) x ∈ U (.inr w)) :
    ∃ t₀ : Finset (Global.FinitePlace ℚ), ∀ t, t₀ ⊆ t →
      HasCompatibleDivisionLevels D t U (divisionGoodLevels D) := by
  have h := eventually_divisionBlock_mem_iff D U (divisionGoodLevels D) hU hu
    (isUniformlyIntegral_divisionGoodLevels D) (eventually_atPlace_mem_divisionGoodLevels D)
  have hf := eventually_cofinite.mp h
  refine ⟨hf.toFinset, fun t ht q hq => ?_⟩
  by_contra hn
  exact hq (ht (hf.mem_toFinset.mpr hn))

end Langlands.Shimura.HarrisClozel
