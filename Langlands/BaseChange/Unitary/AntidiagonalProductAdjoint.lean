import Langlands.BaseChange.Unitary.SimilitudeFieldCompletedGroup
import Langlands.Shimura.Unitary.SimilitudePatternAlgebras

/-! # The antidiagonal adjoint on products of matrix algebras -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

open Shimura MatrixPattern

variable {R : Type*} [CommRing R] {W : Type*} {n : ℕ}
  {E : W → Type*} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  (bar : W → W) (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)

/-- Antidiagonal transpose followed by conjugation from the partner factor. -/
def antidiagonalProductAdjoint : AlgebraInvolution R (∀ w, Matrix (Fin n) (Fin n) (E w)) where
  linear :=
    { toFun := fun x w => (c w).toRingHom.mapMatrix (revTranspose (x (bar w)))
      map_add' := fun x y => by
        funext w i j
        exact (c w).map_add (x (bar w) j.rev i.rev) (y (bar w) j.rev i.rev)
      map_smul' := fun r x => by
        funext w i j
        exact (c w).toLinearMap.map_smul r (x (bar w) j.rev i.rev) }
  map_one := by
    change (fun w => (c w).toRingHom.mapMatrix (revTranspose 1)) = _
    funext w
    rw [revTranspose_one, map_one]
    rfl
  map_mul x y := by
    funext w
    change (c w).toRingHom.mapMatrix (revTranspose (x (bar w) * y (bar w))) =
      (c w).toRingHom.mapMatrix (revTranspose (y (bar w))) *
        (c w).toRingHom.mapMatrix (revTranspose (x (bar w)))
    rw [revTranspose_mul, map_mul]
  involutive x := by
    funext w i j
    change c w (c (bar w) (x (bar (bar w)) i.rev.rev j.rev.rev)) = x w i j
    rw [Fin.rev_rev, Fin.rev_rev]
    exact hc (fun v => x v i j) w

@[simp] theorem antidiagonalProductAdjoint_apply
    (x : ∀ w, Matrix (Fin n) (Fin n) (E w)) (w : W) (i j : Fin n) :
    antidiagonalProductAdjoint bar c hc x w i j = c w (x (bar w) j.rev i.rev) := rfl

variable (p : W → Fin n → Fin n → Prop) (hdiag : ∀ w i, p w i i)
  (htrans : ∀ w ⦃i j k⦄, p w i j → p w j k → p w i k)
  (hp : ∀ w i j, p (bar w) j.rev i.rev → p w i j)

/-- The adjoint on matrices supported on a pattern stable under partner reversal. -/
def antidiagonalPatternAdjoint : AlgebraInvolution R (piSubalgebra R E p hdiag htrans) :=
  (antidiagonalProductAdjoint bar c hc).restrictTo _
    (piSubalgebra_preserved _ bar Fin.rev (fun w => (c w).toRingHom)
      (antidiagonalProductAdjoint_apply bar c hc) hp)

@[simp] theorem antidiagonalPatternAdjoint_apply
    (x : piSubalgebra R E p hdiag htrans) (w : W) (i j : Fin n) :
    (antidiagonalPatternAdjoint bar c hc p hdiag htrans hp x).val w i j =
      c w (x.val (bar w) j.rev i.rev) := rfl

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The partner conjugations on scalar-extended coefficient algebras. -/
def baseChangePartnerConj (w : W) : S ⊗[R] E (bar w) →ₐ[S] S ⊗[R] E w :=
  Algebra.TensorProduct.map (AlgHom.id S S) (c w)

variable [Fintype W] [DecidableEq W]

include hc in
theorem baseChangePartnerConj_involutive (x : ∀ w, S ⊗[R] E w) (w : W) :
    baseChangePartnerConj bar c S w (baseChangePartnerConj bar c S (bar w) (x (bar (bar w)))) =
      x w := by
  obtain ⟨y, rfl⟩ := (Algebra.TensorProduct.piRight R S S E).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul s y =>
      change s ⊗ₜ[R] c w (c (bar w) (y (bar (bar w)))) = s ⊗ₜ[R] y w
      rw [hc y w]
  | add x y hx hy =>
      simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy

variable [∀ w, DecidableRel (p w)]

/-- The entrywise scalar-extension equivalence intertwines the patterned adjoints. -/
theorem piBaseChangeEquiv_antidiagonalPatternAdjoint
    (x : S ⊗[R] piSubalgebra R E p hdiag htrans) :
    piBaseChangeEquiv R E p hdiag htrans S
        ((antidiagonalPatternAdjoint bar c hc p hdiag htrans hp).baseChange S x) =
      antidiagonalPatternAdjoint bar (baseChangePartnerConj bar c S)
        (baseChangePartnerConj_involutive bar c hc S) p hdiag htrans hp
        (piBaseChangeEquiv R E p hdiag htrans S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
      apply Subtype.ext
      funext w i j
      rw [AlgebraInvolution.baseChange_tmul, piBaseChangeEquiv_tmul_apply,
        antidiagonalPatternAdjoint_apply, antidiagonalPatternAdjoint_apply,
        piBaseChangeEquiv_tmul_apply]
      rfl
  | add x y hx hy =>
      rw [AlgebraInvolution.apply_add, map_add, map_add, AlgebraInvolution.apply_add, hx, hy]

end Langlands.BaseChange.Unitary
