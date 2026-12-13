import Langlands.BaseChange.Unitary.BlockSimilitudeSchemes
import Langlands.Shimura.Unitary.CentralExchangeSplitting
import Langlands.GroupScheme.Dynamic.GeneralLinear

/-! # Splitting an adjoint-stable matrix support by coefficient projection -/

set_option autoImplicit false
noncomputable section

universe u
namespace Langlands.BaseChange.Unitary

open Shimura MatrixPattern

variable {W : Type u} {bar : W → W} {n : ℕ} {R : Type u} [CommRing R]
  {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w}

/-- A projection onto a copy of the ground ring supported on one factor,
whose complementary idempotent is its conjugate. -/
structure PartnerProjection (c : ∀ w, E (bar w) →ₐ[R] E w) where
  index : W
  proj : E index →ₐ[R] R
  e : ∀ w, E w
  proj_e : proj (e index) = 1
  off (w : W) : w ≠ index → e w = 0
  exchange (w : W) : c w (e (bar w)) = 1 - e w
  scalar (x : ∀ w, E w) (w : W) : e w * algebraMap R (E w) (proj (x index)) = e w * x w

namespace PartnerProjection

variable (P : PartnerProjection c) (p : AdjointPattern bar n)

theorem idem (w : W) : P.e w * P.e w = P.e w := by
  simpa only [P.proj_e, map_one, mul_one] using (P.scalar P.e w).symm

/-- The selected support algebra over the ground ring. -/
abbrev selected := subalgebra R R (p.rel P.index) (p.refl P.index) (p.trans P.index)

/-- The matrix projection onto the selected coefficient factor. -/
def project : p.algebra R E →+* P.selected p where
  toFun x := ⟨P.proj.toRingHom.mapMatrix (x.val P.index), by
    intro i j hij
    change P.proj (x.val P.index i j) = 0
    rw [(mem_piSubalgebra _ _ _ _ _ _).mp x.property P.index i j hij, map_zero]⟩
  map_zero' := Subtype.ext (map_zero P.proj.toRingHom.mapMatrix)
  map_one' := Subtype.ext (map_one P.proj.toRingHom.mapMatrix)
  map_add' x y := Subtype.ext (map_add P.proj.toRingHom.mapMatrix (x.val P.index) (y.val P.index))
  map_mul' x y := Subtype.ext (map_mul P.proj.toRingHom.mapMatrix (x.val P.index) (y.val P.index))

@[simp] theorem project_apply (x : p.algebra R E) (i j : Fin n) :
    (P.project p x).val i j = P.proj (x.val P.index i j) := rfl

/-- The central idempotent on the supported matrices. -/
def projector : p.algebra R E :=
  ⟨fun w => P.e w • (1 : Matrix (Fin n) (Fin n) (E w)), by
    rw [mem_piSubalgebra]
    intro w i j hij
    have hne : i ≠ j := by rintro rfl; exact hij (p.refl w i)
    rw [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]⟩

/-- Lift a matrix by extension of coefficients and projection onto the chosen summand. -/
def lift (x : P.selected p) : p.algebra R E :=
  ⟨fun w => P.e w • (algebraMap R (E w)).mapMatrix x.val, by
    rw [mem_piSubalgebra]
    intro w i j hij
    change P.e w * algebraMap R (E w) (x.val i j) = 0
    by_cases hw : w = P.index
    · subst w
      rw [x.property i j hij, map_zero, mul_zero]
    · rw [P.off w hw, zero_mul]⟩

theorem lift_mul (x y : P.selected p) : P.lift p (x * y) = P.lift p x * P.lift p y := by
  apply Subtype.ext
  funext w
  change P.e w • (algebraMap R (E w)).mapMatrix (x.val * y.val) =
    (P.e w • (algebraMap R (E w)).mapMatrix x.val) * (P.e w • (algebraMap R (E w)).mapMatrix y.val)
  rw [map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, P.idem]

theorem project_lift (x : P.selected p) : P.project p (P.lift p x) = x := by
  apply Subtype.ext
  ext i j
  change P.proj (P.e P.index * algebraMap R (E P.index) (x.val i j)) = _
  rw [map_mul, P.proj_e, one_mul, P.proj.commutes, Algebra.algebraMap_self_apply]

theorem lift_project (x : p.algebra R E) : P.lift p (P.project p x) = P.projector p * x := by
  apply Subtype.ext
  funext w
  change P.e w • (algebraMap R (E w)).mapMatrix (P.project p x).val = (P.e w • (1 : Matrix _ _ _)) * x.val w
  rw [Matrix.smul_mul, one_mul]
  exact Matrix.ext fun i j => P.scalar (fun v => x.val v i j) w

variable (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)

theorem adjoint_projector : p.adjoint c hc (P.projector p) = 1 - P.projector p := by
  apply Subtype.ext
  funext w i j
  change c w (P.e (bar w) * (1 : Matrix (Fin n) (Fin n) (E (bar w))) j.rev i.rev) =
    (1 : Matrix (Fin n) (Fin n) (E w)) i j - P.e w * (1 : Matrix (Fin n) (Fin n) (E w)) i j
  by_cases h : i = j
  · subst j; simp [P.exchange]
  · simp [h, Ne.symm h]

/-- The coefficient splitting induces a central exchange splitting on every
adjoint-stable pattern, including the upper triangular pattern. -/
def splitting : AlgebraInvolution.CentralExchangeSplitting (p.adjoint c hc) (P.selected p) where
  idempotent := P.projector p
  idempotent_mul_self := by
    apply Subtype.ext
    funext w
    change (P.e w • (1 : Matrix (Fin n) (Fin n) (E w))) * (P.e w • 1) = P.e w • 1
    rw [Matrix.smul_mul, one_mul, smul_smul, P.idem]
  idempotent_mul_comm x := by
    apply Subtype.ext
    funext w
    change (P.e w • (1 : Matrix (Fin n) (Fin n) (E w))) * x.val w = x.val w * (P.e w • 1)
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  involution_idempotent := P.adjoint_projector p hc
  projection := P.project p
  lift := P.lift p
  lift_mul := P.lift_mul p
  projection_lift := P.project_lift p
  lift_projection := P.lift_project p

/-- A similitude is determined by the selected matrix unit and its multiplier. -/
def equiv : (p.adjoint c hc).similitudes ≃* (P.selected p)ˣ × Rˣ :=
  (P.splitting p hc).similitudesEquiv

@[simp] theorem equiv_apply (x : (p.adjoint c hc).similitudes) (i j : Fin n) :
    (P.equiv p hc x).1.val.val i j = P.proj (x.val.1.val.val P.index i j) := rfl

@[simp] theorem equiv_snd (x : (p.adjoint c hc).similitudes) :
    (P.equiv p hc x).2 = x.val.2 := rfl

/-- Reconstruction entry by entry in terms of the selected matrix and its inverse. -/
theorem reconstruct (x : (p.adjoint c hc).similitudes) (w : W) (i j : Fin n) :
    x.val.1.val.val w i j =
      P.e w * algebraMap R (E w) ((P.equiv p hc x).1.val.val i j) +
      x.val.2.val • c w (P.e (bar w) * algebraMap R (E (bar w))
        ((P.equiv p hc x).1.inv.val j.rev i.rev)) :=
  congrArg (fun y : p.algebra R E => y.val w i j)
    ((P.splitting p hc).liftValue_projection x).symm

open Langlands.GroupScheme.GeneralLinear

private def selectedUnit (x : (p.adjoint c hc).similitudes) :
    (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.map (P.selected p).val.toMonoidHom (P.equiv p hc x).1

theorem diagonal_iff (x : (p.adjoint c hc).similitudes) :
    (∀ w i j, i ≠ j → x.val.1.val.val w i j = 0) ↔
      ∀ i j, i ≠ j → (P.equiv p hc x).1.val.val i j = 0 := by
  constructor
  · intro h i j hij
    rw [equiv_apply, h _ _ _ hij, map_zero]
  · intro h w i j hij
    let L := blockLeviSubgroup R (fun i : Fin n => (i.val : ℤ))
    have hm : P.selectedUnit p hc x ∈ L := fun i j hne => h i j (ne_of_apply_ne (fun i : Fin n => (i.val : ℤ)) hne)
    have hi : (P.equiv p hc x).1.inv.val j.rev i.rev = 0 :=
      (mem_blockLeviSubgroup R _).mp (L.inv_mem hm) j.rev i.rev (by
        simp [ne_eq, Fin.val_inj, Ne.symm hij])
    rw [P.reconstruct p hc x, h i j hij, hi, map_zero, map_zero, mul_zero, mul_zero,
      map_zero, smul_zero, zero_add]

theorem upper_iff (x : (p.adjoint c hc).similitudes) :
    (∀ w i j, j < i → x.val.1.val.val w i j = 0) ↔
      ∀ i j, j < i → (P.equiv p hc x).1.val.val i j = 0 := by
  constructor
  · intro h i j hij
    rw [equiv_apply, h _ _ _ hij, map_zero]
  · intro h w i j hij
    let L := blockParabolicSubgroup R (fun i : Fin n => -(i.val : ℤ))
    have hm : P.selectedUnit p hc x ∈ L := by
      apply (mem_blockParabolicSubgroup R _).mpr
      intro i j hlt
      exact h i j (by simpa only [neg_lt_neg_iff, Nat.cast_lt, ← Fin.lt_def] using hlt)
    have hi : (P.equiv p hc x).1.inv.val j.rev i.rev = 0 :=
      (mem_blockParabolicSubgroup R _).mp (L.inv_mem hm) j.rev i.rev (by
        simp only [neg_lt_neg_iff, Nat.cast_lt, ← Fin.lt_def, Fin.rev_lt_rev, hij])
    rw [P.reconstruct p hc x, h i j hij, hi, map_zero, map_zero, mul_zero, mul_zero,
      map_zero, smul_zero, zero_add]

theorem diagonal_one_iff (x : (p.adjoint c hc).similitudes)
    (hu : ∀ w i j, j < i → x.val.1.val.val w i j = 0) (hm : x.val.2 = 1) :
    (∀ w i, x.val.1.val.val w i i = 1) ↔ ∀ i, (P.equiv p hc x).1.val.val i i = 1 := by
  constructor
  · intro h i
    rw [equiv_apply, h, map_one]
  · intro h w i
    let L := blockUnipotentSubgroup R (fun i : Fin n => -(i.val : ℤ))
    have hg : P.selectedUnit p hc x ∈ L := by
      apply (mem_blockUnipotentSubgroup R _).mpr
      intro i j hle
      simp only [neg_le_neg_iff, Nat.cast_le, ← Fin.le_def] at hle
      rcases hle.eq_or_lt with he|hl
      · subst j; exact (h i).trans (Matrix.one_apply_eq _).symm
      · exact ((P.upper_iff p hc x).mp hu i j hl).trans (Matrix.one_apply_ne hl.ne').symm
    have hi : (P.equiv p hc x).1.inv.val i.rev i.rev = 1 :=
      ((mem_blockUnipotentSubgroup R _).mp (L.inv_mem hg) i.rev i.rev le_rfl).trans
        (Matrix.one_apply_eq _)
    rw [P.reconstruct p hc x, h, hi, hm, Units.val_one, one_smul, map_one, map_one,
      mul_one, mul_one, P.exchange, add_sub_cancel]

end PartnerProjection
end Langlands.BaseChange.Unitary
