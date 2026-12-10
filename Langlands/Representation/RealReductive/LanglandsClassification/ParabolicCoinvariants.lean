import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof
import Langlands.Representation.RealReductive.InductionDensity
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.ParabolicLeviAlgebra

/-! # Levi actions on ordinary parabolic coinvariants -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.Algebra.LieCentralRadical (baseChangeHom_tmul)

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

private theorem mul_sub_mul_mem_nilradical_of_mem_leviLie
    (A : P.leviLieSubalgebra) {Y : 𝔸} (hY : Y ∈ P.nilradical) :
    (A : 𝔸) * Y - Y * A ∈ P.nilradical := by
  have hA := P.mem_leviLie.mp A.prop
  have hzero : (A : 𝔸) ∈ P.rootSpace 0 :=
    P.mem_rootSpace_iff.mpr ⟨hA.1, fun H => by
      simpa only [LinearMap.zero_apply, zero_smul] using
        sub_eq_zero.mpr (hA.2 H H.prop).eq.symm⟩
  apply P.apply_mem_nilradical_of_rootSpace
    (LinearMap.mulLeft ℝ (A : 𝔸) - LinearMap.mulRight ℝ (A : 𝔸)) _ hY
  intro α hα Z hZ
  apply (le_iSup₂ (f := fun β (_ : β ∈ P.positiveRoots) => P.rootSpace β) α hα)
  simpa only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    zero_add] using P.lie_mem_rootSpace hzero hZ

/-- The complex Levi normalizes the complexified nilradical. -/
theorem lie_complexLeviInclusion_mem_complexNilradical (A : ℂ ⊗[ℝ] P.leviLieSubalgebra)
    {Y : R.complexLieAlgebra} (hY : Y ∈ P.complexNilradical) :
    ⁅P.complexLeviInclusion A, Y⁆ ∈ P.complexNilradical := by
  induction A using TensorProduct.inductionOn with
  | tmul c A =>
    obtain ⟨z, rfl⟩ := hY
    induction z using TensorProduct.inductionOn with
    | tmul d Z =>
      rw [complexLeviInclusion, baseChangeHom_tmul, LinearMap.baseChange_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul]
      apply Submodule.tmul_mem_baseChange_of_mem
      show ((⁅P.leviInclusion A, Z.val⁆ : R.lieAlgebra) : 𝔸) ∈ P.nilradical
      rw [LieSubalgebra.coe_bracket, Ring.lie_def]
      exact P.mul_sub_mul_mem_nilradical_of_mem_leviLie A Z.prop
    | add z z' hz hz' =>
      rw [← LieAlgebra.ad_apply (R := ℂ), map_add, map_add,
        LieAlgebra.ad_apply, LieAlgebra.ad_apply]
      exact add_mem hz hz'
  | add A A' hA hA' =>
    rw [map_add, add_lie]
    exact add_mem hA hA'

end ParabolicPair

namespace GKModule

variable (P : ParabolicPair R) (X : GKModule.{u, v, w} R)

private theorem lieAction_complexLevi_mem_nilradicalPower_one (A : ℂ ⊗[ℝ] P.leviLieSubalgebra) :
    X.nilradicalPower P 1 ≤ (X.nilradicalPower P 1).comap (X.lieAction (P.complexLeviInclusion A)) := by
  conv_lhs => rw [nilradicalPower_succ]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨Y, hY, z, -, rfl⟩
  let B := P.complexLeviInclusion A
  change X.lieAction B (X.lieAction Y z) ∈ X.nilradicalPower P 1
  have h : X.lieAction B (X.lieAction Y z) =
      X.lieAction Y (X.lieAction B z) + X.lieAction ⁅B, Y⁆ z := by
    rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, add_sub_cancel]
  rw [h]
  exact add_mem (X.lieAction_mem_nilradicalPower_one P hY _)
    (X.lieAction_mem_nilradicalPower_one P (P.lie_complexLeviInclusion_mem_complexNilradical A hY) _)

/-- The complex Levi action on `X ⧸ 𝔫_ℂ X`. -/
def nilradicalQuotientLevi :
    (ℂ ⊗[ℝ] P.leviLieSubalgebra) →ₗ⁅ℂ⁆ Module.End ℂ (X.Space ⧸ X.nilradicalPower P 1) :=
  Langlands.Archimedean.quotientLieAction (X.lieAction.comp P.complexLeviInclusion)
    (X.nilradicalPower P 1) (X.lieAction_complexLevi_mem_nilradicalPower_one P)

@[simp] theorem nilradicalQuotientLevi_mk (A : ℂ ⊗[ℝ] P.leviLieSubalgebra) (x : X.Space) :
    X.nilradicalQuotientLevi P A (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (X.lieAction (P.complexLeviInclusion A) x) :=
  rfl

/-- The compact Levi action on `X ⧸ 𝔫_ℂ X`. -/
def nilradicalQuotientCompactLevi :
    P.compactLevi →* Module.End ℂ (X.Space ⧸ X.nilradicalPower P 1) :=
  quotientEndHom (X.compactAction.comp P.compactLevi.subtype) (X.nilradicalPower P 1)
    (fun k _ hx => X.compactAction_mem_nilradicalPower_one P
      (P.compactLeviToZeroLevi k).prop.1 hx)

@[simp] theorem nilradicalQuotientCompactLevi_mk (k : P.compactLevi) (x : X.Space) :
    X.nilradicalQuotientCompactLevi P k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (X.compactAction k x) :=
  rfl

end GKModule
end Langlands.RealReductive
