import Langlands.Galois.FiniteField.ComparisonProof
import Langlands.GroupScheme.Torus.WeilRestrictionSeparable
import Langlands.Endoscopy.Weighted.GeometricPicardPoints

/-! # Residue tensor coordinates ordered by geometric Frobenius -/

noncomputable section
universe u
open Langlands.GroupScheme
open scoped TensorProduct Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Weighted.CyclicDisc

variable (k K Ω : Type u) [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
  [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
  [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
  {n : ℕ} (h : Module.finrank k K = n + 1)

open Galois.FiniteField

/-- List the embeddings by precomposing the given one with powers of inverse Frobenius. -/
def embeddings : Fin (n+1) ≃ (K →ₐ[k] Ω) := by
  let t := IsScalarTower.toAlgHom k K Ω
  let f (i : Fin (n+1)) := t.comp ((geometric k K) ^ i.val).toAlgHom
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · intro i j e
    have hh : orderOf (geometric k K) = n+1 := (geometric_order k K).trans h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := geometric k K) (hh.symm ▸ i.isLt) (hh.symm ▸ j.isLt)
    ext x
    exact t.injective (DFunLike.congr_fun e x)
  · rw [Fintype.card_fin, WeilGm.separableEmbedding_card k K Ω
      (WeilGm.separable_minpoly_splits k K Ω), h]

omit [IsScalarTower k K Ω] [IsAlgClosed Ω] in
private theorem cancel (m : ℕ) (x : K) :
    (arithmetic k Ω ^ m) (algebraMap K Ω ((geometric k K ^ m) x)) = algebraMap K Ω x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ' (geometric k K), AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      arithmetic_apply, ← map_pow, ← arithmetic_apply k K]
    change (arithmetic k Ω ^ m) (algebraMap K Ω ((arithmetic k K)
      ((arithmetic k K).symm _))) = _
    rw [AlgEquiv.apply_symm_apply, ih]

/-- Untwist each embedding coordinate to use the same residue field structure everywhere. -/
def splitRing : K ⊗[k] Ω ≃+* (Fin (n+1) → Ω) := by
  exact (Algebra.TensorProduct.comm k K Ω).toRingEquiv.trans
    ((WeilGm.separableEmbeddingDecomposition k K Ω
        (WeilGm.separable_minpoly_splits k K Ω)).toRingEquiv.trans
      ((RingEquiv.piCongrLeft' (fun _ => Ω) (embeddings k K Ω h).symm).trans
        (RingEquiv.piCongrRight fun i => (arithmetic k Ω ^ i.val).toRingEquiv)))

theorem splitRing_tmul (x : K) (y : Ω) (i : Fin (n+1)) :
    splitRing k K Ω h (x ⊗ₜ[k] y) i = algebraMap K Ω x * (arithmetic k Ω ^ i.val) y := by
  change (arithmetic k Ω ^ i.val) (y * algebraMap K Ω ((geometric k K ^ i.val) x)) = _
  rw [map_mul, cancel, mul_comm]

/-- The cyclic coefficient coordinates are linear over the residue field. -/
def split : K ⊗[k] Ω ≃ₐ[K] (Fin (n+1) → Ω) :=
  AlgEquiv.ofRingEquiv (f := splitRing k K Ω h) fun x => by
    funext i
    change splitRing k K Ω h (x ⊗ₜ[k] 1) i = algebraMap K Ω x
    rw [splitRing_tmul,map_one,mul_one]

/-- The projection to one branch as a residue algebra homomorphism. -/
def branch (i : Fin (n+1)) : K ⊗[k] Ω →ₐ[K] Ω :=
  (Pi.evalAlgHom K _ i).comp (split k K Ω h).toAlgHom

theorem branch_tmul (i : Fin (n+1)) (x : K) (y : Ω) :
    branch k K Ω h i (x ⊗ₜ[k] y) = algebraMap K Ω x * (arithmetic k Ω ^ i.val) y :=
  splitRing_tmul k K Ω h x y i

/-- The geometric coefficient change, over the residue field. -/
abbrev scalar : K ⊗[k] Ω →ₐ[K] K ⊗[k] Ω :=
  Algebra.TensorProduct.map (AlgHom.id K K) (FiniteField.geometricFrobenius k Ω).toAlgHom

theorem branch_succ (i : Fin n) :
    (branch k K Ω h i.succ).comp (scalar k K Ω) = branch k K Ω h i.castSucc := by
  ext x
  change branch k K Ω h i.succ (1 ⊗ₜ[k] (FiniteField.geometricFrobenius k Ω) x) =
    branch k K Ω h i.castSucc (1 ⊗ₜ[k] x)
  rw [branch_tmul,branch_tmul,Fin.val_succ,pow_succ,AlgEquiv.mul_apply,
    arithmetic_apply,FiniteField.geometricFrobenius_pow_card]
  rfl

variable [Algebra.IsAlgebraic K Ω]

omit [IsAlgClosed Ω] in
private theorem arithmetic_pow (m : ℕ) (y : Ω) : (arithmetic k Ω ^ m) y = y ^ (Nat.card k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',AlgEquiv.mul_apply,arithmetic_apply,ih,pow_succ,pow_mul]

theorem branch_zero :
    (branch k K Ω h 0).comp (scalar k K Ω) =
      (FiniteField.geometricFrobenius K Ω).toAlgHom.comp (branch k K Ω h (Fin.last n)) := by
  ext x
  change branch k K Ω h 0 (1 ⊗ₜ[k] (FiniteField.geometricFrobenius k Ω) x) =
    (FiniteField.geometricFrobenius K Ω) (branch k K Ω h (Fin.last n) (1 ⊗ₜ[k] x))
  rw [branch_tmul,branch_tmul,map_one,one_mul,one_mul,Fin.val_zero,pow_zero,AlgEquiv.one_apply,
    eq_comm,FiniteField.geometricFrobenius_eq_iff,Module.natCard_eq_pow_finrank (K := k) (V := K),
    h,pow_succ',pow_mul,FiniteField.geometricFrobenius_pow_card,arithmetic_pow,Fin.val_last]

end Langlands.Endoscopy.Weighted.CyclicDisc
