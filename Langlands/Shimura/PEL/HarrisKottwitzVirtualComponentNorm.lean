import Langlands.Algebra.SeparableTensorProof
import Langlands.Algebra.TensorNormSplit
import Langlands.Algebra.ReducedNormRegular
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Norms over a chosen component of a subfield -/

noncomputable section
open scoped TensorProduct
open Langlands.Algebra.SeparableTensor

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {L M J F G : Type} [Field L] [Field M] [CharZero M] [Algebra L M]
  [Field J] [CharZero J] [Field F] [CharZero F] [Field G] [CharZero G]

/-- Extend the coefficient field and retain the component prescribed on `L`. -/
def componentMap (ι : J →+* F) (α : L →+* F) :
    letI := α.toAlgebra
    J ⊗[ℚ] M →ₐ[ℚ] F ⊗[L] M := by
  letI := α.toAlgebra
  exact Algebra.TensorProduct.productMap
    ((algebraMap F (F ⊗[L] M)).comp ι).toRatAlgHom
    (Algebra.TensorProduct.includeRight (A := F) (B := M) (R := L)).toRingHom.toRatAlgHom

theorem componentMap_tmul (ι : J →+* F) (α : L →+* F) (x : J) (m : M) :
    letI := α.toAlgebra
    componentMap ι α (x ⊗ₜ[ℚ] m) = ι x ⊗ₜ[L] m := by
  let := α.toAlgebra
  change (ι x ⊗ₜ[L] (1 : M)) * (1 ⊗ₜ[L] m : F ⊗[L] M) = _
  simp

/-- Determinant of multiplication on the component above `α`. -/
def componentNorm (ι : J →+* F) (α : L →+* F) : J ⊗[ℚ] M →* F :=
  letI := α.toAlgebra
  (Algebra.norm F).comp (componentMap ι α).toMonoidHom

variable [FiniteDimensional L M]

theorem componentNorm_map (ι : J →+* F) (α : L →+* F) (β : F →+* G)
    (x : J ⊗[ℚ] M) :
    β (componentNorm ι α x) = componentNorm (β.comp ι) (β.comp α) x := by
  let := α.toAlgebra
  let := (β.comp α).toAlgebra
  let f : F →ₐ[L] G := { β with commutes' := fun _ => rfl }
  have h : Algebra.TensorProduct.map f (AlgHom.id L M) (componentMap ι α x) =
      componentMap (β.comp ι) (β.comp α) x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m => rw [componentMap_tmul, componentMap_tmul, Algebra.TensorProduct.map_tmul]; rfl
  exact (CentralSimple.norm_baseChange_naturality (Module.finBasis L M) f _).symm.trans
    (congrArg (Algebra.norm G) h)

/-- Evaluate both factors of a rational tensor in one field. -/
def tensorValue (ι : J →+* F) (s : M →+* F) : J ⊗[ℚ] M →ₐ[ℚ] F :=
  Algebra.TensorProduct.productMap ι.toRatAlgHom s.toRatAlgHom

theorem componentNorm_eq_prod [CharZero L] [IsAlgClosed F] (ι : J →+* F) (α : L →+* F)
    (x : J ⊗[ℚ] M) :
    letI := α.toAlgebra
    componentNorm ι α x = ∏ s : M →ₐ[L] F, tensorValue ι s.toRingHom x := by
  classical
  let := α.toAlgebra
  let e := AlgEquiv.ofBijective (embeddingEvaluation L M F)
    (embeddingEvaluationStatement L M F (fun _ => IsAlgClosed.splits _))
  change Algebra.norm F (componentMap ι α x) = _
  rw [← Algebra.norm_eq_of_algEquiv e, Langlands.Algebra.norm_pi]
  refine Finset.prod_congr rfl fun s _ => ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a m => rw [componentMap_tmul]; rfl

omit [FiniteDimensional L M] in
theorem componentNorm_left {I : Type} [Field I] [CharZero I]
    (ι : J →+* F) (α : L →+* F) (φ : I →+* J) (x : I ⊗[ℚ] M) :
    componentNorm ι α (Algebra.TensorProduct.map φ.toRatAlgHom (AlgHom.id ℚ M) x) =
      componentNorm (ι.comp φ) α x := by
  let := α.toAlgebra
  apply congrArg (Algebra.norm F)
  change componentMap ι α (Algebra.TensorProduct.map φ.toRatAlgHom (AlgHom.id ℚ M) x) = componentMap (ι.comp φ) α x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m => rw [Algebra.TensorProduct.map_tmul, componentMap_tmul, componentMap_tmul]; rfl

private theorem componentNorm_right_closed [CharZero L] [IsAlgClosed F]
    (ι : J →+* F) (α : L →+* F) (c : M ≃ₐ[ℚ] M) (d : L ≃+* L)
    (hc : ∀ a, c (algebraMap L M a) = algebraMap L M (d a)) (x : J ⊗[ℚ] M) :
    componentNorm ι α (Algebra.TensorProduct.map (AlgHom.id ℚ J) c.toAlgHom x) =
      componentNorm ι (α.comp d.toRingHom) x := by
  classical
  let := α.toAlgebra
  let f : (letI := α.toAlgebra; M →ₐ[L] F) →
      (letI := (α.comp d.toRingHom).toAlgebra; M →ₐ[L] F) := fun s =>
    @AlgHom.mk L M F _ _ _ _ (α.comp d.toRingHom).toAlgebra (s.toRingHom.comp c.toRingEquiv.toRingHom) (fun a => by
      change s (c (algebraMap L M a)) = α (d a)
      rw [hc]; exact s.commutes _)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · intro s t h
      ext m
      obtain ⟨a, rfl⟩ := c.surjective m
      exact DFunLike.congr_fun h a
    · trans Module.finrank L M
      · exact AlgHom.card_of_splits L M F (fun _ => IsAlgClosed.splits _)
      · let := (α.comp d.toRingHom).toAlgebra
        exact (AlgHom.card_of_splits L M F (fun _ => IsAlgClosed.splits _)).symm
  rw [componentNorm_eq_prod, componentNorm_eq_prod]
  refine Fintype.prod_bijective f hf _ _ fun s => ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m => rfl

theorem componentNorm_right [CharZero L] (ι : J →+* F) (α : L →+* F)
    (c : M ≃ₐ[ℚ] M) (d : L ≃+* L)
    (hc : ∀ a, c (algebraMap L M a) = algebraMap L M (d a)) (x : J ⊗[ℚ] M) :
    componentNorm ι α (Algebra.TensorProduct.map (AlgHom.id ℚ J) c.toAlgHom x) =
      componentNorm ι (α.comp d.toRingHom) x := by
  let β := algebraMap F (AlgebraicClosure F)
  apply β.injective
  rw [componentNorm_map, componentNorm_map]
  exact componentNorm_right_closed _ _ c d hc x

end Langlands.Shimura.PEL.KottwitzPointCount
