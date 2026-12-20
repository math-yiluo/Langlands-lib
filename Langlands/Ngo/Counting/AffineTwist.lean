import Langlands.Ngo.Counting.AffineLangWeil
import Langlands.Ngo.Counting.PeriodicAlgebra
import Langlands.Ngo.Counting.TwistedComponent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import WeilConjectures.TraceFormula.FrobeniusFixedPointsFinite

/-! # Twisted points of an integral affine variety -/

noncomputable section
set_option autoImplicit false

open TensorProduct FiniteField

namespace Langlands.Ngo.Counting

universe u

variable {k : Type u} [Field k] [Fintype k] {Ω : Type u} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] {A : Type u} [CommRing A] [Algebra k A]

/-- Specialize the point estimate to a descended algebra and lift a point. -/
theorem PeriodicFrobenius.exists_point [IsAlgClosed Ω] {B : Type u} [CommRing B]
    [Algebra Ω B] [Algebra.FiniteType Ω B] [IsDomain B] {T : B →+* B}
    (h : PeriodicFrobenius k Ω T.toAddMonoidHom) (d : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ) (y : B →ₐ[Ω] Ω), ∀ b, y ((T ^ (d*m+1)) b) = y b ^ (Fintype.card k ^ (d*m+1)) := by
  let : Algebra k B := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := h.fixedAlgebra_finiteType
  have := h.fixedBaseChange_isDomain
  obtain ⟨m, ⟨x⟩⟩ := (affinePointEstimate k h.fixedAlgebra Ω).exists_point d hd
  let E := galoisExtension k (d*m+1)
  let j : E →ₐ[k] Ω := IsAlgClosed.lift
  have : Finite E := Module.finite_of_finite k
  let := Fintype.ofFinite E
  have he : Fintype.card E = Fintype.card k ^ (d*m+1) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact nat_card_galoisExtension k _ (Nat.succ_ne_zero _)
  refine ⟨m, h.exists_equivariant_point (d*m+1) (j.comp x) (fun b => ?_)⟩
  rw [AlgHom.comp_apply, ← he, ← map_pow, pow_card]

variable {r : A ≃ₐ[k] A} {n : ℕ} {P : Ideal (Ω ⊗[k] A)}
  (hs : P.comap (twistedFrob k Ω r n).toAlgHom.toRingHom = P)

/-- The endomorphism induced on the coordinate algebra of a stable component. -/
def componentFrob (hs : P.comap (twistedFrob k Ω r n).toAlgHom.toRingHom = P) :
    ((Ω ⊗[k] A) ⧸ P) →+* ((Ω ⊗[k] A) ⧸ P) :=
  Ideal.quotientMap P (twistedFrob k Ω r n).toAlgHom.toRingHom hs.ge

theorem componentFrob_mk (x : Ω ⊗[k] A) :
    componentFrob hs (Ideal.Quotient.mk P x) = Ideal.Quotient.mk P (twistedFrob k Ω r n x) :=
  Ideal.quotientMap_mk

theorem componentFrob_pow_mk (m : ℕ) (x : Ω ⊗[k] A) :
    (componentFrob hs ^ m) (Ideal.Quotient.mk P x) =
      Ideal.Quotient.mk P ((twistedFrob k Ω r n ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ' (twistedFrob k Ω r n), AlgEquiv.mul_apply]
    change componentFrob hs ((componentFrob hs ^ m) _) = _
    rw [ih, componentFrob_mk]

theorem componentFrob_periodic {d : ℕ} (hd : 0 < d) (hr : r ^ d = 1)
    (K : Type u) [Field K] [Fintype K] (hK : Fintype.card K = Fintype.card k ^ n) :
    PeriodicFrobenius K Ω (componentFrob hs).toAddMonoidHom := by
  constructor
  · intro a z
    change componentFrob hs (a • z) = _ • componentFrob hs z
    have ha : componentFrob hs (algebraMap Ω _ a) = algebraMap Ω _ (a ^ Nat.card K) := by
      change componentFrob hs (Ideal.Quotient.mk P (a ⊗ₜ[k] 1)) =
        Ideal.Quotient.mk P ((a ^ Nat.card K) ⊗ₜ[k] 1)
      rw [componentFrob_mk, twistedFrob_tmul, map_one, Nat.card_eq_fintype_card, hK]
    exact (congrArg (componentFrob hs) (Algebra.smul_def a z)).trans
      ((map_mul (componentFrob hs) _ _).trans
        ((congrArg (· * componentFrob hs z) ha).trans
          (Algebra.smul_def (a ^ Nat.card K) (componentFrob hs z)).symm))
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨m, hm, hx⟩ := twistedFrob_periodic k Ω r hd hr n x
    refine ⟨m, hm, ?_⟩
    change (componentFrob hs ^ m) _ = _
    rw [componentFrob_pow_mk, hx]

variable (Ω)

/-- Arithmetic Frobenius can realize the given automorphism at a geometric point. -/
theorem exists_arithmetic_twist [IsAlgClosed Ω] [IsDomain A] [Algebra.FiniteType k A]
    (r : A ≃ₐ[k] A) {d : ℕ} (hd : 0 < d) (hr : r ^ d = 1) :
    ∃ (l : ℕ), 0 < l ∧ ∃ x : A →ₐ[k] Ω, ∀ a, x (r a) = x a ^ (Fintype.card k ^ l) := by
  obtain ⟨n, hn, P, hP, hs⟩ := exists_twisted_component k Ω r
  have : P.IsPrime := hP.1.1
  let K := galoisExtension k n
  have : Finite K := Module.finite_of_finite k
  let := Fintype.ofFinite K
  let j : K →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra K Ω := j.toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  have : Algebra.IsAlgebraic K Ω := .tower_top (K := k) _
  have hK : Fintype.card K = Fintype.card k ^ n := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact nat_card_galoisExtension k _ hn.ne'
  have : Algebra.FiniteType Ω ((Ω ⊗[k] A) ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Ω P) (Ideal.Quotient.mkₐ_surjective Ω P)
  obtain ⟨m, y, hy⟩ := (componentFrob_periodic hs hd hr K hK).exists_point d hd
  let x : A →ₐ[k] Ω := (y.restrictScalars k).comp ((Ideal.Quotient.mkₐ k P).comp
    Algebra.TensorProduct.includeRight)
  refine ⟨n * (d*m+1), Nat.mul_pos hn (Nat.succ_pos _), x, fun a => ?_⟩
  have he := hy (Ideal.Quotient.mk P ((1 : Ω) ⊗ₜ[k] a))
  have hpow : r ^ (d*m+1) = r := by rw [pow_succ, pow_mul, hr, one_pow, one_mul]
  rw [componentFrob_pow_mk, twistedFrob_pow_tmul, one_pow, hpow, hK, ← pow_mul] at he
  exact he

open AlgebraicGeometry.ProEtale.CondensedRing

/-- A positive power of geometric Frobenius realizes the prescribed twist. -/
theorem exists_geometric_twist [IsDomain A] [Algebra.FiniteType k A]
    (r : A ≃ₐ[k] A) {d : ℕ} (hd : 0 < d) (hr : r ^ d = 1) :
    ∃ (l : ℕ), 0 < l ∧ ∃ x : A →ₐ[k] AlgebraicClosure k, ∀ a,
      (geometricFrobenius k (AlgebraicClosure k) ^ l) (x a) = x (r a) := by
  obtain ⟨l, hl, x, hx⟩ := exists_arithmetic_twist (AlgebraicClosure k) r⁻¹ hd
    (by rw [inv_pow, hr, inv_one])
  refine ⟨l, hl, x, fun a => ?_⟩
  have h := hx (r a)
  change x (r.symm (r a)) = _ at h
  rw [r.symm_apply_apply, ← Nat.card_eq_fintype_card] at h
  rw [h, map_pow, geometricFrobenius_pow_apply_pow_card_pow]

end Langlands.Ngo.Counting
