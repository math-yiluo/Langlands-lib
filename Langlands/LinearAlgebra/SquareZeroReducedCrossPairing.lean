import Langlands.LinearAlgebra.SquareZeroGraphPairing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Reduction of the cross pairing of a split isotropic summand -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.LinearAlgebra.SquareZeroGraphPairing

open SquareZeroTensorGraph (reduce reduce_tmul coefficients coefficients_tmul)

variable {k I P Q : Type*} [Field k]
  [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

local notation "R" => TrivSqZeroExt k I
local notation "X" => (R ⊗[k] P) × (R ⊗[k] Q)

variable (B : AmbientPairing k I P Q)

private def first : P →ₗ[k] X :=
  ((LinearMap.inl R (R ⊗[k] P) (R ⊗[k] Q)).restrictScalars k).comp
    (TensorProduct.mk k R P 1)

private def second : Q →ₗ[k] X :=
  ((LinearMap.inr R (R ⊗[k] P) (R ⊗[k] Q)).restrictScalars k).comp
    (TensorProduct.mk k R Q 1)

/-- The reduced cross pairing on the original two vector spaces. -/
def reducedCross : Q →ₗ[k] Module.Dual k P where
  toFun z := ((TrivSqZeroExt.fstHom k k I).toLinearMap.comp ((B (second z)).restrictScalars k)).comp first
  map_add' z w := by
    apply LinearMap.ext
    intro p
    change (B (second (z + w)) (first p)).fst = (B (second z) (first p)).fst + (B (second w) (first p)).fst
    rw [map_add, map_add, LinearMap.add_apply, TrivSqZeroExt.fst_add]
  map_smul' r z := by
    apply LinearMap.ext
    intro p
    change (B (second (r • z)) (first p)).fst = r • (B (second z) (first p)).fst
    rw [map_smul (second : Q →ₗ[k] X), ← IsScalarTower.algebraMap_smul R r,
      map_smul, LinearMap.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul]
    rfl

@[simp] theorem reducedCross_apply (z : Q) (p : P) :
    reducedCross B z p = (B (0, (1 : R) ⊗ₜ[k] z) ((1 : R) ⊗ₜ[k] p, 0)).fst := rfl

private theorem reducedCross_reduce (z : R ⊗[k] Q) (p : P) :
    (B (0, z) ((1 : R) ⊗ₜ[k] p, 0)).fst = reducedCross B (reduce z) p := by
  induction z using TensorProduct.inductionOn with
  | tmul r q =>
    rw [reduce_tmul, map_smul, LinearMap.smul_apply, reducedCross_apply]
    have he : ((0, r ⊗ₜ[k] q) : X) = r • (0, (1 : R) ⊗ₜ[k] q) := by
      refine Prod.ext (smul_zero r).symm ?_
      change r ⊗ₜ[k] q = r • ((1 : R) ⊗ₜ[k] q)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul]
    rfl
  | add z w hz hw =>
    rw [show ((0, z + w) : X) = (0, z) + (0, w) from Prod.ext (zero_add _).symm rfl]
    simp only [map_add, LinearMap.add_apply, TrivSqZeroExt.fst_add, hz, hw]

private theorem reducedCross_surjective (hB : Function.Surjective B)
    (hIso : ∀ (p q : R ⊗[k] P), B (p, 0) (q, 0) = 0) : Function.Surjective (reducedCross B) := by
  intro l
  let lR := ((TrivSqZeroExt.inlAlgHom k k I).toLinearMap.comp l).liftBaseChange R
  obtain ⟨z, hz⟩ := hB (lR.comp (LinearMap.fst R _ _))
  refine ⟨reduce z.2, LinearMap.ext fun p => ?_⟩
  let w : R ⊗[k] P := (1 : R) ⊗ₜ[k] p
  have hw : B z (w, 0) = TrivSqZeroExt.inl (l p) := by
    rw [hz, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.liftBaseChange_one_tmul]
    rfl
  have he : z = (z.1, 0) + (0, z.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  rw [he, map_add, LinearMap.add_apply, hIso, zero_add] at hw
  rw [← reducedCross_reduce B z.2 p]
  exact congrArg TrivSqZeroExt.fst hw

private theorem reducedCross_injective (hSkew : ∀ (x y : X), B x y = -B y x)
    (hOrth : ∀ (y : X), y.2 = 0 ↔ ∀ p : R ⊗[k] P, B (p, 0) y = 0) :
    Function.Injective (reducedCross B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro z hz
  have h (p : R ⊗[k] P) : (B (0, (1 : R) ⊗ₜ[k] z) (p, 0)).fst = 0 := by
    induction p using TensorProduct.inductionOn with
    | tmul r p =>
      have he : ((r ⊗ₜ[k] p, 0) : X) = r • ((1 : R) ⊗ₜ[k] p, 0) := by
        refine Prod.ext ?_ (smul_zero r).symm
        change r ⊗ₜ[k] p = r • ((1 : R) ⊗ₜ[k] p)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, smul_eq_mul, TrivSqZeroExt.fst_mul, ← reducedCross_apply,
        show reducedCross B z = 0 from hz, LinearMap.zero_apply, mul_zero]
    | add z w hz hw =>
      rw [show ((z + w, 0) : X) = (z, 0) + (w, 0) from Prod.ext rfl (zero_add _).symm]
      simp only [map_add, TrivSqZeroExt.fst_add, hz, hw, add_zero]
  cases subsingleton_or_nontrivial I with
  | inl hI =>
    let := hI
    have he := (hOrth (0, (1 : R) ⊗ₜ[k] z)).mpr fun p => by
      rw [hSkew]
      apply neg_eq_zero.mpr
      exact TrivSqZeroExt.ext (h p) (Subsingleton.elim _ _)
    simpa using congrArg (reduce (k := k) (I := I)) he
  | inr hI =>
    let := hI
    obtain ⟨i, hi⟩ := exists_ne (0 : I)
    have he : ((0, TrivSqZeroExt.inr i ⊗ₜ[k] z) : X) =
        (TrivSqZeroExt.inr i : R) • (0, (1 : R) ⊗ₜ[k] z) := by
      refine Prod.ext (smul_zero _).symm ?_
      change TrivSqZeroExt.inr i ⊗ₜ[k] z = (TrivSqZeroExt.inr i : R) • ((1 : R) ⊗ₜ[k] z)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hmul (r : R) : (TrivSqZeroExt.inr i : R) • r = TrivSqZeroExt.inr (r.fst • i) := by
      change (TrivSqZeroExt.inr i : R) * r = _
      nth_rw 1 [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r]
      simp [mul_add, TrivSqZeroExt.inr_mul_inl, op_smul_eq_smul]
    have hz' := (hOrth (0, TrivSqZeroExt.inr i ⊗ₜ[k] z)).mpr fun p => by
      rw [hSkew, he, map_smul, LinearMap.smul_apply, hmul, h p, zero_smul, TrivSqZeroExt.inr_zero, neg_zero]
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hi
    let L := (TensorProduct.lid k Q).toLinearMap.comp (TensorProduct.map l LinearMap.id)
    have hc := congrArg (fun q : R ⊗[k] Q => L (coefficients q)) hz'
    change L (coefficients (TrivSqZeroExt.inr i ⊗ₜ[k] z)) = L (coefficients 0) at hc
    simpa [L, hl] using hc

/-- Skew perfect pairing and a self-annihilating first summand give a
perfect cross pairing after reduction. -/
def reducedCrossEquiv (hB : Function.Surjective B) (hSkew : ∀ (x y : X), B x y = -B y x)
    (hOrth : ∀ (y : X), y.2 = 0 ↔ ∀ p : R ⊗[k] P, B (p, 0) y = 0) : Q ≃ₗ[k] Module.Dual k P :=
  LinearEquiv.ofBijective (reducedCross B) ⟨reducedCross_injective B hSkew hOrth,
    reducedCross_surjective B hB (fun p q => (hOrth (q, 0)).mp rfl p)⟩

@[simp] theorem reducedCrossEquiv_apply (hB : Function.Surjective B)
    (hSkew : ∀ (x y : X), B x y = -B y x)
    (hOrth : ∀ (y : X), y.2 = 0 ↔ ∀ p : R ⊗[k] P, B (p, 0) y = 0) (z : Q) (p : P) :
    reducedCrossEquiv B hB hSkew hOrth z p = (B (0, (1 : R) ⊗ₜ[k] z) ((1 : R) ⊗ₜ[k] p, 0)).fst := rfl

end Langlands.LinearAlgebra.SquareZeroGraphPairing
