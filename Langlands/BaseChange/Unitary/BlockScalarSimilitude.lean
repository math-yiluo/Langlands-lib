import Langlands.BaseChange.Unitary.BlockSimilitudeBaseChange
import Langlands.Group.GL.BlockShapeLabels

/-! # The block scalar inclusion of diagonal similitudes -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.AdjointPattern

open GeneralLinear Shimura MatrixPattern GroupScheme Shimura.AlgebraInvolution.SchemeModel

variable {W : Type u} {bar : W → W} {m n : ℕ}
  (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)
  (hm : ∀ w, (B w).length = m)

/-- The block label, using a common ordinal for the number of blocks. -/
def label (w : W) (i : Fin n) : Fin m := Fin.cast (hm w) ((B w).coordinateBlock i)

theorem label_surjective (w : W) : Function.Surjective (label B hm w) :=
  (finCongr (hm w)).surjective.comp (B w).coordinateBlock_surjective

theorem label_eq_iff (w : W) (i j : Fin n) :
    label B hm w i = label B hm w j ↔ (B w).sameBlock i j :=
  (finCongr (hm w)).injective.eq_iff

include hB in
theorem label_rev (w : W) (i : Fin n) :
    label B hm (bar w) i.rev = (label B hm w i).rev := by
  apply Fin.ext
  change ((B (bar w)).coordinateBlock i.rev).val = (label B hm w i).rev.val
  rw [hB, BlockShape.coordinateBlock_reverse_rev, Fin.val_rev, Fin.val_rev]
  exact congrArg (fun t : ℕ => t - (((B w).coordinateBlock i).val + 1)) (hm w)

variable {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)]
  [∀ w, Algebra R (E w)]

/-- Repeat each diagonal coordinate at all positions with its label. -/
def repeatDiagonal (bar : W → W) : (diagonal bar m).algebra R E →ₐ[R]
    (diagonal bar n).algebra R E :=
  (diagonalEquiv bar n R E).toAlgHom.comp
    (({ toFun := fun x w i => x w (label B hm w i)
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl } : (∀ w, Fin m → E w) →ₐ[R] (∀ w, Fin n → E w)).comp
          (diagonalEquiv bar m R E).symm.toAlgHom)

/-- The algebra homomorphism from a diagonal of size `m` to the block algebra. -/
def blockScalar : (diagonal bar m).algebra R E →ₐ[R] (blocks B hB).algebra R E :=
  (inclusion (diagonal_le (blocks B hB))).comp (repeatDiagonal B hm bar)

@[simp] theorem blockScalar_diag (x : (diagonal bar m).algebra R E) (w : W) (i : Fin n) :
    (blockScalar B hB hm x).val w i i = x.val w (label B hm w i) (label B hm w i) :=
  Matrix.diagonal_apply_eq _ _

@[simp] theorem blockScalar_off (x : (diagonal bar m).algebra R E) (w : W) {i j : Fin n}
    (h : i ≠ j) : (blockScalar B hB hm x).val w i j = 0 := Matrix.diagonal_apply_ne _ h

/-- A linear retraction reads one position in each nonempty block. -/
def blockRetraction : (blocks B hB).algebra R E →ₗ[R] (diagonal bar m).algebra R E :=
  (diagonalEquiv bar m R E).toLinearMap.comp ({
    toFun := fun x w i => x.val w (Function.surjInv (label_surjective B hm w) i)
      (Function.surjInv (label_surjective B hm w) i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : (blocks B hB).algebra R E →ₗ[R] (∀ w, Fin m → E w))

theorem blockRetraction_apply (x : (diagonal bar m).algebra R E) :
    blockRetraction B hB hm (blockScalar B hB hm x) = x := by
  apply (diagonalEquiv bar m R E).symm.injective
  change (diagonalEquiv bar m R E).symm (diagonalEquiv bar m R E _) = _
  rw [AlgEquiv.symm_apply_apply]
  funext w i
  let j := Function.surjInv (label_surjective B hm w) i
  change (blockScalar B hB hm x).val w j j = x.val w i i
  rw [blockScalar_diag, show label B hm w j = i from Function.surjInv_eq _ _]

variable (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)

theorem blockScalar_adjoint (x : (diagonal bar m).algebra R E) :
    blockScalar B hB hm ((diagonal bar m).adjoint c hc x) =
      (blocks B hB).adjoint c hc (blockScalar B hB hm x) := by
  apply Subtype.ext
  funext w i j
  change _ = c w ((blockScalar B hB hm x).val (bar w) j.rev i.rev)
  by_cases hij : i = j
  · subst j
    rw [blockScalar_diag, blockScalar_diag, label_rev B hB hm]
    rfl
  · rw [blockScalar_off B hB hm _ w hij,
      blockScalar_off B hB hm _ _ (Fin.rev_injective.ne (Ne.symm hij)), map_zero]

variable [Fintype W] {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))

/-- The block scalar homomorphism retains the multiplier. -/
def blockScalarHom : (diagonal bar m).group c hc b ⟶ (blocks B hB).group c hc b :=
  mapHom ((diagonal bar m).adjoint c hc) ((blocks B hB).adjoint c hc)
    ((diagonal bar m).entryBasis b) ((blocks B hB).entryBasis b)
    (blockScalar B hB hm) (blockScalar_adjoint B hB hm c hc)

theorem blockScalar_closed : IsClosedSubgroup (blockScalarHom B hB hm c hc b) :=
  isClosedSubgroup_mapHom ((diagonal bar m).adjoint c hc) ((blocks B hB).adjoint c hc)
    ((diagonal bar m).entryBasis b) ((blocks B hB).entryBasis b)
    (blockScalar B hB hm) (blockScalar_adjoint B hB hm c hc)
    (blockRetraction B hB hm) (blockRetraction_apply B hB hm)

variable [DecidableEq W] (S : Type u) [CommRing S] [Algebra R S]

private theorem scalar_square (x : (diagonal bar m).algebra R E) :
    let t := diagonal bar m
    let a := blocks B hB
    piBaseChangeEquiv R E a.rel a.refl a.trans S (1 ⊗ₜ[R] blockScalar B hB hm x) =
      blockScalar (E := fun w => S ⊗[R] E w) B hB hm
        (piBaseChangeEquiv R E t.rel t.refl t.trans S (1 ⊗ₜ[R] x)) := by
  intro t a
  apply Subtype.ext
  funext w i j
  rw [piBaseChangeEquiv_tmul_apply]
  by_cases hij : i = j
  · subst j
    rw [blockScalar_diag, blockScalar_diag, piBaseChangeEquiv_tmul_apply]
  · rw [blockScalar_off B hB hm _ w hij, blockScalar_off B hB hm _ w hij,
      TensorProduct.tmul_zero]

set_option maxHeartbeats 800000 in
theorem baseChangeIso_blockScalar :
    (GroupScheme.baseChange (Spec.algebraMap R S)).map (blockScalarHom B hB hm c hc b) ≫
        ((blocks B hB).baseChangeIso c hc b S).hom =
      ((diagonal bar m).baseChangeIso c hc b S).hom ≫
        blockScalarHom (E := fun w => S ⊗[R] E w) B hB hm (baseChangePartnerConj bar c S)
          (baseChangePartnerConj_involutive bar c hc S) (fun w => (b w).baseChange S) := by
  unfold baseChangeIso blockScalarHom
  apply presentedBaseChange_naturality (CommRingCat.of S)
  exact scalar_square B hB hm S

end Langlands.BaseChange.Unitary.AdjointPattern
