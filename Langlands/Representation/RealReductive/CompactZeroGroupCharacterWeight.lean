import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement
import Langlands.Representation.RealReductive.TemperedCompactZeroGroup

/-! # Character integrability when the norm-one group is compact -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) [CompactSpace R.zeroGroup]

/-- The covariant test function whose restriction to the compact norm-one group is one. -/
def compactZeroGroupTestFunction (hI : R.IsInnerType) (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ)) : TestFunction R χ := by
  letI := moduleNormedRing A
  letI := moduleNormedAlgebra A
  letI := (R.zeroReductive hI).expChartedSpace
  letI : CompactSpace (R.zeroReductive hI).zeroGroup := by
    rw [R.zeroGroup_zeroReductive hI]
    exact isCompact_iff_compactSpace.mp
      (by simpa only [Subgroup.coe_top] using (isCompact_univ : IsCompact (Set.univ : Set R.zeroGroup)))
  refine ⟨R.extendTestFunction hI χ (fun _ => 1),
    R.extendTestFunction_mem_testFunction hI χ hχ ?_⟩
  exact ⟨contMDiff_const, HasCompactSupport.of_compactSpace _, fun _ _ => by simp⟩

@[simp]
theorem compactZeroGroupTestFunction_apply_zeroGroup
    (hI : R.IsInnerType) (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ)) (g : R.zeroGroup) :
    (R.compactZeroGroupTestFunction hI χ hχ : G → ℂ) (g : G) = 1 :=
  congrFun (R.extendTestFunction_restrict hI χ (fun _ => 1)) g

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- On a compact norm-one group, testing against the constant one gives absolute
integrability of the regular character. -/
theorem integrable_regularCharacter_of_compact_zeroGroup
    (hI : R.IsInnerType) {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    Integrable Θ μ := by
  let f := R.compactZeroGroupTestFunction hI χ hχ
  have h := hΘ.2.1 (f : G → ℂ) f.property
  simpa only [f, compactZeroGroupTestFunction_apply_zeroGroup, one_mul] using h

/-- The weight integrability statement holds with exponent zero when the norm-one
group is compact. -/
theorem temperedCharacterWeightIntegrable_of_compact_zeroGroup :
    TemperedCharacterWeightIntegrableStatement.{u, v, w} R := by
  intro hI d μ _ π χ Θ hIrr _ hAct hΘ
  let : Nontrivial π.Space := hIrr.1
  have hχ := continuous_splitCharacter_of_nontrivial χ hAct
  refine ⟨0, le_rfl, ?_⟩
  simpa only [neg_zero, Real.rpow_zero, R.sphericalXi_eq_one_of_compact_zeroGroup d, mul_one,
    Complex.ofReal_one] using R.integrable_regularCharacter_of_compact_zeroGroup hI hχ hΘ

end Langlands.RealReductive.RealReductiveGroup
