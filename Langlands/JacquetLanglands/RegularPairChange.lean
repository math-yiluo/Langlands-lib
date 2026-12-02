import Langlands.Algebra.ReducedCharpoly
import Langlands.JacquetLanglands.RegularElliptic

/-! # Matching regular pairs under change of coefficient field -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.CentralSimple _root_.Polynomial

universe u v

set_option maxHeartbeats 1200000

variable {F D : Type u} {F' D' : Type v} [Field F] [Field F'] [DivisionRing D] [DivisionRing D']
  [Algebra F D] [Algebra F' D'] [FiniteDimensional F D] [FiniteDimensional F' D']
  [Algebra.IsCentral F D] [Algebra.IsCentral F' D']
  (e : F ≃+* F') (f : D ≃+* D')
  (hf : ∀ a : F, f (algebraMap F D a) = algebraMap F' D' (e a))

local instance : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

local instance : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e

private def scalarLinearEquiv : F ≃ₛₗ[e.toRingHom] F' :=
  { e.toAddEquiv with
    map_smul' := fun a b => e.map_mul a b }

include hf in
private def divisionLinearEquiv : D ≃ₛₗ[e.toRingHom] D' :=
  { f.toAddEquiv with
    map_smul' := by
      intro a x
      change f (a • x) = e a • f x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hf] }

include hf in
/-- The reduced characteristic polynomial is natural under a compatible change of field and
algebra. The two fields and division models may have different carrier universes. -/
theorem reducedCharpoly_map_ringEquiv (a : D) :
    (reducedCharpoly F D a).map e.toRingHom = reducedCharpoly F' D' (f a) := by
  let t := divisionLinearEquiv e f hf
  let c := Finsupp.mapRange.linearEquiv (α := Fin (Module.finrank F D)) (scalarLinearEquiv e)
  let b := Module.finBasis F D
  let b' := Module.Basis.ofRepr ((t.symm.trans b.repr).trans c :
    D' ≃ₗ[F'] (Fin (Module.finrank F D) →₀ F'))
  have hdim : Module.finrank F' D' = Module.finrank F D := by
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  have hdegree : reducedDegree F' D' = reducedDegree F D := congrArg Nat.sqrt hdim
  have hrepr (x : D) (i : Fin (Module.finrank F D)) : b'.repr (f x) i = e (b.repr x i) := by
    change c (b.repr (t.symm (f x))) i = _
    rw [show t.symm (f x) = x from t.symm_apply_apply x]
    rfl
  have hb (j : Fin (Module.finrank F D)) : b' j = f (b j) := by
    apply b'.repr.injective
    ext i
    rw [Module.Basis.repr_self, hrepr, Module.Basis.repr_self]
    by_cases h : i = j
    · subst i
      simp
    · simp [Finsupp.single_eq_of_ne h]
  have hmat : (Algebra.leftMulMatrix b a).map e.toRingHom = Algebra.leftMulMatrix b' (f a) := by
    ext i j
    rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      hb j, ← map_mul f, hrepr]
    rfl
  have hpow := congrArg Matrix.charpoly hmat
  rw [Matrix.charpoly_map, charpoly_leftMulMatrix_eq_reducedCharpoly_pow,
    charpoly_leftMulMatrix_eq_reducedCharpoly_pow, Polynomial.map_pow, hdegree] at hpow
  exact Langlands.Polynomial.eq_of_monic_pow_eq ((reducedCharpoly_monic F D a).map e.toRingHom)
    (reducedCharpoly_monic F' D' (f a)) (reducedDegree_pos F D).ne' hpow

include hf in
/-- Applying compatible field and algebra equivalences to a regular pair preserves matching. -/
theorem Corresponds.map_ringEquiv {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}
    (h : Corresponds F D g g') : Corresponds F' D'
      (Matrix.GeneralLinearGroup.map e.toRingHom g) (Units.map f.toMonoidHom g') := by
  let x : GeneralLinear n F' := Matrix.GeneralLinearGroup.map e.toRingHom g
  let x' : D'ˣ := Units.map f.toMonoidHom g'
  have hsplit : x.val.charpoly = g.val.charpoly.map e.toRingHom := Matrix.charpoly_map _ _
  have hdiv : reducedCharpoly F' D' x'.val = (reducedCharpoly F D g'.val).map e.toRingHom :=
    (reducedCharpoly_map_ringEquiv e f hf g'.val).symm
  refine ⟨⟨?_, ?_⟩, ?_, hsplit.trans ((congrArg (Polynomial.map e.toRingHom) h.2.2).trans hdiv.symm)⟩
  · change x.val.charpoly.Separable
    rw [hsplit]
    exact h.1.1.map
  · change Irreducible x.val.charpoly
    rw [hsplit]
    change Irreducible ((Polynomial.mapEquiv e) g.val.charpoly)
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).2 h.1.2
  · change (reducedCharpoly F' D' x'.val).Separable
    rw [hdiv]
    exact h.2.1.map

end Langlands.JacquetLanglands
