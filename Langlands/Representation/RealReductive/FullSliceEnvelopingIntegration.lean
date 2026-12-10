import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.HarishChandraManifoldEnvelopingAction
import Langlands.Representation.Archimedean.HarishChandraIntegratedEnvelopingAction

/-! # Enveloping differentiation of full-slice integrals -/

noncomputable section

open Function Langlands.Analysis Langlands.Archimedean MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

variable (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
  {χ : R.splitComponent →* ℂˣ}

/-- For a full slice with trivial split Lie component, manifold tests and slice tests
are the same functions. -/
def fullSliceTestEquiv : ManifoldTestFunction I G ≃ₗ[ℂ] TestFunction R χ where
  toFun f := ⟨f.val, (R.mem_testFunction_of_fullSlice h₀ hs).mpr f.property⟩
  invFun f := ⟨f.val, (R.mem_testFunction_of_fullSlice h₀ hs).mp f.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp]
theorem coe_fullSliceTestEquiv (f : ManifoldTestFunction I G) :
    ((R.fullSliceTestEquiv h₀ hs f : TestFunction R χ) : G → ℂ) = f.val := rfl

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (π : HilbertRepresentation.{v, w} G)

local notation "m" => μ.map (R.fullSliceEquiv h₀)
local notation "Hπ" => harishChandraSpace R π.toFrechet
local notation "Uπ" => UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R π.toFrechet)

/-- Pushing Haar measure forward along the full-slice equivalence identifies the two
integrated actions. -/
theorem integratedOperator_fullSliceTestEquiv (f : ManifoldTestFunction I G) (x : π.Space) :
    integratedOperator π μ (R.fullSliceTestEquiv h₀ hs f : TestFunction R χ) x =
      integratedManifoldTestAction I π.action π.continuous_action m f x := by
  rw [integratedOperator_apply, integratedManifoldTestAction_apply]
  exact ((R.fullSliceEquiv h₀).toHomeomorph.measurableEmbedding.integral_map
    (μ := μ) (fun g => f.val g • π.action g x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- An enveloping derivative of a full-slice test acts by the corresponding
Harish-Chandra operator on integrated vectors that belong to the Harish-Chandra space. -/
theorem integratedOperator_fullSliceEnveloping
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (z : U) (f : ManifoldTestFunction I G)
    (x : π.Space) (y : Hπ)
    (hy : integratedOperator π μ (R.fullSliceTestEquiv h₀ hs f : TestFunction R χ) x = y.val) :
    integratedOperator π μ (R.fullSliceTestEquiv h₀ hs
      (leftRegularTestEnvelopingAction I (R.expChartEnvelopingEquiv z) f) : TestFunction R χ) x =
      (Uπ z y).val := by
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let into := R.harishChandraIntoManifoldSmooth π hadm
  have hy' : smoothIntegratedManifoldTestAction I π.action π.continuous_action m f x = into y :=
    Subtype.ext ((R.integratedOperator_fullSliceTestEquiv (χ := χ) h₀ hs μ π f x).symm.trans hy)
  calc
    _ = (smoothIntegratedManifoldTestAction I π.action π.continuous_action m
      (leftRegularTestEnvelopingAction I (R.expChartEnvelopingEquiv z) f) x : π.Space) :=
        R.integratedOperator_fullSliceTestEquiv h₀ hs μ π _ x
    _ = (SmoothVectorManifold.envelopingAction I π.action (R.expChartEnvelopingEquiv z)
        (into y) : π.Space) := by
      rw [smoothIntegratedManifoldTestAction_enveloping_apply, hy']
    _ = (Uπ z y).val :=
      congrArg Subtype.val (R.harishChandraIntoManifoldSmooth_enveloping π hadm z y).symm

end Langlands.RealReductive.RealReductiveGroup
