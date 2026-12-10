import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.RealReductive.CompactFiniteDifferential
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # Enveloping actions in the exponential chart -/

noncomputable section

open Function Langlands.Archimedean Langlands.Analysis
open scoped ContDiff Manifold TensorProduct Topology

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
local notation "Uₘ" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)

/-- Transport of enveloping elements to the exponential chart. -/
def expChartEnvelopingEquiv : U ≃ₐ[ℂ] Uₘ :=
  Langlands.Algebra.LieEnvelopingEquiv.enveloping
    (Langlands.Algebra.LieEnvelopingEquiv.complex R.expChartLieEquiv)

@[simp]
theorem expChartEnvelopingEquiv_ι_tmul (c : ℂ) (X : R.lieAlgebra) :
    R.expChartEnvelopingEquiv (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] R.expChartLieEquiv X) := by
  rw [expChartEnvelopingEquiv, Langlands.Algebra.LieEnvelopingEquiv.enveloping_generator,
    Langlands.Algebra.LieEnvelopingEquiv.complex_tmul]

variable (π : HilbertRepresentation.{v, w} G)

local notation "Hπ" => harishChandraSpace R π.toFrechet
local notation "Sπ" => Archimedean.smoothVectors I π.action

/-- The Harish-Chandra vectors are smooth in the exponential chart. -/
def harishChandraIntoManifoldSmooth (hadm : IsAdmissibleLC π.action R.maximalCompact) :
    Hπ →ₗ[ℂ] Sπ :=
  Submodule.inclusion <| by
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
    exact R.compactFinite_le_smoothVectors π hadm

@[simp]
theorem coe_harishChandraIntoManifoldSmooth
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (x : Hπ) :
    (R.harishChandraIntoManifoldSmooth π hadm x : π.Space) = x.val := rfl

private theorem lieDerivative_eq_lieDerivativeFrechet (X : R.lieAlgebra) (x : Sπ) :
    lieDerivative I π.action (R.expChartLieEquiv X) x =
      lieDerivativeFrechet R π.toFrechet X x.val := by
  let γ (t : ℝ) := R.exp (t • X)
  have h₀ : γ 0 = 1 := by simp [γ]
  let F := orbitMap π.action x.val
  have hF : MDifferentiableAt I 𝓘(ℝ, π.Space) F (γ 0) :=
    (x.property : Archimedean.IsSmoothVector I π.action x.val).mdifferentiableAt (by simp)
  let D : G → R.lieAlgebra →L[ℝ] π.Space := fun g => mfderiv I 𝓘(ℝ, π.Space) F g
  have hD : HasFDerivAt (F ∘ γ) ((D (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight X)) 0 :=
    (hF.hasMFDerivAt.comp 0
      (R.hasMFDerivAt_of_hasDerivAt_toUnits h₀ (R.hasDerivAt_toUnits_exp_smul X))).hasFDerivAt
  let w : π.Space := lieDerivative I π.action (R.expChartLieEquiv X) x.val
  have hD' : HasDerivAt (fun t => π.action (γ t) x.val) w 0 := by
    change HasDerivAt (F ∘ γ) (D 1 X) 0
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, h₀] using hD.hasDerivAt
  have h : HasLieDerivativeFrechet R π.toFrechet X x.val w := by
    change Filter.Tendsto (fun t : ℝ => t⁻¹ • (π.action (γ t) x.val - x.val))
      (𝓝[≠] 0) (𝓝 w)
    have hSlope := hD'.tendsto_slope_zero
    simp only [zero_add, h₀, map_one, one_apply_eq_self] at hSlope
    exact hSlope
  exact h.lieDerivativeFrechet_eq.symm

/-- Inclusion of the Harish-Chandra vectors respects the enveloping actions
after identifying the ambient Lie algebra with the tangent Lie algebra. -/
theorem harishChandraIntoManifoldSmooth_enveloping
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (z : U) (x : Hπ) :
    R.harishChandraIntoManifoldSmooth π hadm
        (UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R π.toFrechet) z x) =
      SmoothVectorManifold.envelopingAction I π.action (R.expChartEnvelopingEquiv z)
        (R.harishChandraIntoManifoldSmooth π hadm x) := by
  induction z using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing x with
  | algebraMap c =>
    simp only [AlgEquiv.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | «ι» Z =>
    revert x
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      intro x
      apply Subtype.ext
      rw [coe_harishChandraIntoManifoldSmooth, UniversalEnvelopingAlgebra.lift_ι_apply,
        expChartEnvelopingEquiv_ι_tmul, SmoothVectorManifold.envelopingAction_ι_tmul,
        R.lieDerivative_eq_lieDerivativeFrechet]
      rw [harishChandraLieAction_tmul, LinearMap.smul_apply, Submodule.coe_smul]
      have h := (isHarishChandraModuleOf_harishChandra R π.toFrechet).2.1 X x
      rw [harishChandraLieAction_tmul, one_smul] at h
      change c • ((harishChandraLieOperator R π.toFrechet X x : Hπ) : π.toFrechet.Space) =
        c • lieDerivativeFrechet R π.toFrechet X x.val
      rw [h]
    | add Z W hZ hW =>
      intro x
      simp only [map_add, LinearMap.add_apply, hZ, hW]
  | mul Z W hZ hW =>
    simp only [map_mul, Module.End.mul_apply, hZ, hW]
  | add Z W hZ hW =>
    simp only [map_add, LinearMap.add_apply, hZ, hW]

end Langlands.RealReductive.RealReductiveGroup
