import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.Archimedean.RelativeCohomologyTangent

/-!
# The tangent quotient and the Cartan complement

The projection used in the Lefschetz density induces an equivalence from the tangent
quotient of the Harish-Chandra pair to the complex Cartan complement.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "𝔨" => R.harishChandraPair.kAlgebra.toSubmodule

private theorem complexPProjection_comp_complexPInclusion :
    R.complexPProjection ∘ₗ R.complexPInclusion = LinearMap.id := by
  rw [complexPProjection, complexPInclusion, ← LinearMap.baseChange_comp,
    Submodule.projectionOnto_comp_subtype, LinearMap.baseChange_id]

private theorem kAlgebra_le_ker_complexPProjection :
    𝔨 ≤ LinearMap.ker R.complexPProjection := by
  change LinearMap.range (R.realKAlgebra.toSubmodule.subtype.baseChange ℂ) ≤ _
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, complexPProjection, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, Submodule.projectionOnto_comp_subtype_eq_zero,
    LinearMap.baseChange_zero, LinearMap.zero_apply]

private theorem sub_complexPInclusion_projection_mem (x : R.complexLieAlgebra) :
    x - R.complexPInclusion (R.complexPProjection x) ∈ 𝔨 := by
  change x - R.complexPInclusion (R.complexPProjection x) ∈
    R.realKAlgebra.toSubmodule.baseChange ℂ
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [complexPProjection, complexPInclusion, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, ← TensorProduct.tmul_sub]
    exact Submodule.tmul_mem_baseChange_of_mem z
      (Submodule.sub_projection_mem R.isCompl_realKAlgebra_pSpace.symm X)
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy

/-- The tangent quotient is linearly equivalent to the complexified Cartan complement. -/
def tangentQuotientEquivComplexP :
    (R.complexLieAlgebra ⧸ 𝔨) ≃ₗ[ℂ] ℂ ⊗[ℝ] R.pSpace :=
  LinearEquiv.ofLinearMap
    ((𝔨).liftQ R.complexPProjection (kAlgebra_le_ker_complexPProjection R))
    ((𝔨).mkQ ∘ₗ R.complexPInclusion)
    (LinearMap.ext fun y => LinearMap.congr_fun
      (complexPProjection_comp_complexPInclusion R) y)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := (𝔨).mkQ_surjective y
      change (𝔨).mkQ (R.complexPInclusion (R.complexPProjection x)) = (𝔨).mkQ x
      exact ((Submodule.Quotient.eq 𝔨).2 (sub_complexPInclusion_projection_mem R x)).symm)

@[simp]
theorem tangentQuotientEquivComplexP_apply_mkQ (x : R.complexLieAlgebra) :
    R.tangentQuotientEquivComplexP ((𝔨).mkQ x) = R.complexPProjection x := rfl

@[simp]
theorem tangentQuotientEquivComplexP_symm_apply (y : ℂ ⊗[ℝ] R.pSpace) :
    R.tangentQuotientEquivComplexP.symm y = (𝔨).mkQ (R.complexPInclusion y) := rfl

/-- On the Cartan complement, the tangent action of `k⁻¹` after the quotient map of `D`
is the compression of `Ad(k⁻¹) ∘ D`. -/
theorem tangentQuotientEquivComplexP_conj (k : R.maximalCompact)
    (D : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) (hD : 𝔨 ≤ (𝔨).comap D) :
    R.tangentQuotientEquivComplexP.toLinearMap ∘ₗ
      (R.harishChandraPair.tangentAction k⁻¹ ∘ₗ (𝔨).mapQ 𝔨 D hD) ∘ₗ
      R.tangentQuotientEquivComplexP.symm.toLinearMap =
      R.complexPProjection ∘ₗ (R.complexAdjoint (k : G)⁻¹).toLinearEquiv.toLinearMap ∘ₗ
        D ∘ₗ R.complexPInclusion := by
  apply LinearMap.ext
  intro y
  change R.tangentQuotientEquivComplexP (R.harishChandraPair.tangentAction k⁻¹
    ((𝔨).mkQ (D (R.complexPInclusion y)))) =
    R.complexPProjection (R.complexAdjoint (k : G)⁻¹ (D (R.complexPInclusion y)))
  rw [Archimedean.HarishChandraPair.tangentAction_apply_mkQ,
    tangentQuotientEquivComplexP_apply_mkQ, harishChandraPair_ad, pairAdjoint_eq_complexAdjoint]
  rfl

end Langlands.RealReductive.RealReductiveGroup
