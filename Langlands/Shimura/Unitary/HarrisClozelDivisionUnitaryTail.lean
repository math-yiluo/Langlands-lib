import Langlands.Shimura.Unitary.HarrisClozelAdelicFibreCentralizers
import Langlands.Shimura.Unitary.HarrisClozelUnitaryFibreCoset
import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreCoset

/-! # The good tail of a regular twisted norm fibre over `ℚ`

Let `a ∈ Aˣ` be regular, `y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a`, and `y' ∈ G₀(𝔸_ℚ)` whose image in
`G_ℚ(𝔸_ℚ)` is `g⁻¹ (1 ⊗ a) g`. Outside a finite set of places, the components of `y`, `y'` and `g`
lie in the good levels and the twisted coset conditions for the good levels hold at `y` and `y'`
(`exists_finset_isDivisionUnitaryTail`). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "jA" => AdelicGroupPoints.map ℚ G₀ GQ (unitaryDivisionInclusion D)

/-- The good tail condition outside a finite set `T` of places of `ℚ` for `y ∈ G_ℚ(𝔸_ℚ)`,
`y' ∈ G₀(𝔸_ℚ)` and `g ∈ G_ℚ(𝔸_ℚ)`: at every place `i ∉ T` the components `y_i`, `y'_i` and `g_i`
lie in the good levels, and the twisted coset condition for the good level holds at `y_i` (for
the local twist `θ_i`) and at `y'_i` (for the identity). -/
def IsDivisionUnitaryTail (y : AdelicGroupPoints ℚ GQ) (y' : AdelicGroupPoints ℚ G₀)
    (g : AdelicGroupPoints ℚ GQ) (T : Finset (Place ℚ)) : Prop :=
  ∀ i ∉ T,
    atPlace ℚ GQ i y ∈ divisionGoodLevels D i ∧
    IsTwistedCosetCondition (divisionRationalLocalTwist D i) (atPlace ℚ GQ i y)
      (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)) ∧
    atPlace ℚ G₀ i y' ∈ unitaryGoodLevels D i ∧
    IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ i)) (atPlace ℚ G₀ i y')
      (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)) ∧
    atPlace ℚ GQ i g ∈ divisionGoodLevels D i

/-- The good tail condition is inherited by larger finite sets of places. -/
theorem IsDivisionUnitaryTail.mono {y : AdelicGroupPoints ℚ GQ} {y' : AdelicGroupPoints ℚ G₀}
    {g : AdelicGroupPoints ℚ GQ} {T T' : Finset (Place ℚ)} (h : IsDivisionUnitaryTail D y y' g T)
    (hT : T ⊆ T') : IsDivisionUnitaryTail D y y' g T' :=
  fun i hi => h i fun hiT => hi (hT hiT)

/-- **The good tail of a regular twisted norm fibre.** Let `a ∈ Aˣ` have separable reduced
characteristic polynomial, `y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a` and `y' ∈ G₀(𝔸_ℚ)` with image
`g⁻¹ (1 ⊗ a) g` in `G_ℚ(𝔸_ℚ)`. There is a finite set `T₀` of places of `ℚ`, containing the
places of `divisionBadPlaces D`, such that the good tail condition holds outside every finite
`T ⊇ T₀`. -/
theorem exists_finset_isDivisionUnitaryTail {a : Aˣ} (hreg : IsRegular F A a)
    {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {y' : AdelicGroupPoints ℚ G₀} {g : AdelicGroupPoints ℚ GQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g) :
    ∃ T₀ : Finset (Place ℚ), divisionBadPlaces D ⊆ T₀ ∧
      ∀ T : Finset (Place ℚ), T₀ ⊆ T → IsDivisionUnitaryTail D y y' g T := by
  classical
  let P : Global.FinitePlace ℚ → Prop := fun q =>
    atPlace ℚ GQ (.inr q) y ∈ divisionGoodLevels D (.inr q) ∧
    IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr q)) (atPlace ℚ GQ (.inr q) y)
      (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) ∧
    atPlace ℚ G₀ (.inr q) y' ∈ unitaryGoodLevels D (.inr q) ∧
    IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inr q)))
      (atPlace ℚ G₀ (.inr q) y')
      (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q))) ∧
    atPlace ℚ GQ (.inr q) g ∈ divisionGoodLevels D (.inr q)
  have hev : ∀ᶠ q : Global.FinitePlace ℚ in cofinite, P q := by
    filter_upwards [eventually_atPlace_mem_divisionGoodLevels D y,
      eventually_isTwistedCosetCondition_of_mul_localTwist D a hreg,
      eventually_atPlace_mem_unitaryGoodLevels D y',
      eventually_isTwistedCosetCondition_unitaryGoodLevels D a hreg,
      eventually_atPlace_mem_divisionGoodLevels D g] with q h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂ _ h₁ (atPlace_mul_divisionRationalLocalTwist D hy _), h₃,
      h₄ _ h₃ ⟨_, affinePointsTarget_atPlace_eq_conj D hy' _⟩, h₅⟩
  let B : Finset (Global.FinitePlace ℚ) := (Filter.eventually_cofinite.1 hev).toFinset
  refine ⟨divisionBadPlaces D ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩, Finset.subset_union_left,
    fun T hT i hi => ?_⟩
  have hbad : i ∉ divisionBadPlaces D := fun h => hi (hT (Finset.mem_union_left _ h))
  obtain ⟨q, rfl, -⟩ := exists_isDivisionGoodPlace_of_not_mem D hbad
  have hq : q ∉ B := fun h =>
    hi (hT (Finset.mem_union_right _ (Finset.mem_map_of_mem _ h)))
  simpa [B, P] using hq

end Langlands.Shimura.HarrisClozel
