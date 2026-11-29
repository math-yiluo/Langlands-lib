import Langlands.GroupScheme.Rational.CubicCentralDefectBrauer
import Langlands.ClassFieldTheory.Global.TensorNormPrimitiveBaseChange

/-! # Scalar extension of the Weil tensor-unit defect -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry groupCohomology
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.IsCentralIsogeny

open Langlands.Algebra
open Langlands.ClassFieldTheory.Local
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {F B L K D M : Type u} [Field F] [Field B] [Field L] [Field K] [Field D] [Field M]
  [Algebra F B] [Algebra F L] [Algebra F K] [Algebra F M]
  [Algebra L M] [Algebra K M] [IsScalarTower F K M] [IsScalarTower F L M]
  [Algebra K D] [Algebra D M] [IsScalarTower K D M]
  [Algebra B L] [Algebra B D] [Algebra B M] [IsScalarTower F B L] [IsScalarTower F B M]
  [IsScalarTower B L M] [IsScalarTower B D M]
  [FiniteDimensional F B] [FiniteDimensional F L] [IsGalois F L]
  [FiniteDimensional K D] [FiniteDimensional K M] [IsGalois K M]
  [Algebra.IsSeparable F B] [Algebra.IsSeparable K D]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {f : G ⟶ H}
  (hf : IsCentralIsogeny f) {ξ : Cocycle H (GaloisCocycle.cover F L)} (d : hf.GaloisLift ξ)
  (n : ℕ) (j : kernel f ≅ WeilGm.normOneTorsion F B n) (e : K ⊗[F] B ≃ₐ[K] D)

/-- The actual central tensor-unit defect, restricted to the new base and
transferred to its coefficient tensor, is again a two-cocycle. -/
def transferNormOneDefectCocycle : cocycles₂ (tensorUnitRepresentation K D M) := by
  let q := kernelNormOneToWeil n j
  let r : Gal(M/K) →* Gal(L/F) := coefficientRestriction
  refine ⟨fun p => Additive.ofMul (transferTensorUnit e (hf.kernelTensorDefect q d
    (r p.1, r p.2))), ?_⟩
  apply (mem_cocycles₂_iff _).mpr
  intro σ τ υ
  have h := congrArg (kernelTensorUnitMap q L) (hf.galoisLift_isMulCocycle₂ ξ d (r σ) (r τ) (r υ))
  have ha : kernelTensorUnitMap q L (r σ • d.defect (r τ, r υ)) =
      tensorAction F B L (r σ) (kernelTensorUnitMap q L (d.defect (r τ, r υ))) :=
    kernelTensorUnitMap_naturality q (r σ).toAlgHom _
  rw [map_mul, map_mul, ha] at h
  have h' := congrArg (transferTensorUnit (M := M) e) h
  rw [map_mul, map_mul, ← map_mul r, ← map_mul r] at h'
  change _ = transferTensorUnit e (tensorAction F B L (coefficientRestriction σ)
    (kernelTensorUnitMap q L (d.defect (r τ, r υ)))) * _ at h'
  rw [← transferTensorUnit_action e] at h'
  exact congrArg Additive.ofMul h'

private theorem eval_tensorUnit_inclusion {P R S : Type u} [Field P] [Field R] [Field S]
    [Algebra P R] [Algebra P S] [Algebra R S] [IsScalarTower P R S]
    [FiniteDimensional P R] [Algebra.IsSeparable P R] [Normal P S]
    (x : (R ⊗[P] S)ˣ) :
    unitEmbeddingEquiv P R S x (IsScalarTower.toAlgHom P R S) =
      Units.map (WeilGm.evaluationCoefficient P R S).toMonoidHom x := by
  apply Units.ext
  change tensorEmbeddingEquiv P R S (x : R ⊗[P] S) (IsScalarTower.toAlgHom P R S) =
    WeilGm.evaluationCoefficient P R S (x : R ⊗[P] S)
  generalize (x : R ⊗[P] S) = t
  induction t using TensorProduct.inductionOn with
  | tmul y z => simp [mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

omit [IsScalarTower F B M] [FiniteDimensional F L] [FiniteDimensional K M] in
private theorem transferTensorUnit_eval
    (he : ∀ b : B, e ((1 : K) ⊗ₜ[F] b) = algebraMap B D b) (x : (B ⊗[F] L)ˣ) :
    unitEmbeddingEquiv K D M (transferTensorUnit e x) (IsScalarTower.toAlgHom K D M) =
      Units.map (algebraMap L M).toMonoidHom (unitEmbeddingEquiv F B L x
        (IsScalarTower.toAlgHom F B L)) := by
  rw [eval_tensorUnit_inclusion, eval_tensorUnit_inclusion]
  apply Units.ext
  change WeilGm.evaluationCoefficient K D M
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : M ≃ₐ[K] M)
      (WeilGm.baseChangeTensorEquiv F K B M
        (Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom F L M) (x : B ⊗[F] L)))) =
    algebraMap L M (WeilGm.evaluationCoefficient F B L (x : B ⊗[F] L))
  generalize (x : B ⊗[F] L) = t
  induction t using TensorProduct.inductionOn with
  | tmul b l =>
    change WeilGm.evaluationCoefficient K D M
      (Algebra.TensorProduct.congr e (AlgEquiv.refl : M ≃ₐ[K] M)
        (WeilGm.baseChangeTensorEquiv F K B M (b ⊗ₜ[F] algebraMap L M l))) = _
    simp only [WeilGm.baseChangeTensorEquiv_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply,
      WeilGm.evaluationCoefficient_tmul, map_mul]
    change (algebraMap D M) (e ((1 : K) ⊗ₜ[F] b)) * algebraMap L M l = _
    rw [he b]
    rw [← IsScalarTower.algebraMap_apply B D M, ← IsScalarTower.algebraMap_apply B L M]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [IsGalois B L]

omit [IsScalarTower F B M] in
/-- Evaluating the transferred obstruction at the new inclusion embedding
agrees with ordinary inflation and restriction of its original Shapiro class. -/
theorem shapiro_transferNormOneDefectCocycle
    (he : ∀ b : B, e ((1 : K) ⊗ₜ[F] b) = algebraMap B D b) :
    (cohomologyIso K D M 2).hom (H2π _ (transferNormOneDefectCocycle (M := M) hf d n j e)) =
      relativeRestriction B D M 2 (relativeInflation B L M 2
        ((cohomologyIso F B L 2).hom
          (hf.kernelTensorObstruction (kernelNormOneToWeil n j) d))) := by
  rw [cohomologyIso_hom, cohomologyIso_hom, kernelTensorObstruction]
  simp only [H2π_comp_map_apply]
  apply congrArg (H2π (unitsRepresentation D M)).hom
  apply Subtype.ext
  funext p
  obtain ⟨σ, τ⟩ := p
  let r : Gal(M/D) →* Gal(L/B) := (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom B)
  have h (s : Gal(M/D)) : coefficientRestriction (s.restrictScalars K) = (r s).restrictScalars F := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap L M).injective
    exact (((s.restrictScalars K).restrictScalars F).restrictNormal_commutes L x).trans
      ((s.restrictScalars B).restrictNormal_commutes L x).symm
  let c := hf.kernelTensorDefect (kernelNormOneToWeil n j) d
  change Additive.ofMul (unitEmbeddingEquiv K D M
      (transferTensorUnit e (c (coefficientRestriction (σ.restrictScalars K),
        coefficientRestriction (τ.restrictScalars K)))) (IsScalarTower.toAlgHom K D M)) =
    Additive.ofMul (Units.map (algebraMap L M).toMonoidHom
      (unitEmbeddingEquiv F B L (c ((r σ).restrictScalars F, (r τ).restrictScalars F))
        (IsScalarTower.toAlgHom F B L)))
  rw [transferTensorUnit_eval e he, h, h]

end Langlands.GroupScheme.IsCentralIsogeny
