import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The trailing term of a characteristic polynomial under commuting multiplication -/

noncomputable section
namespace Langlands.KazhdanPatterson

open HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open Module _root_.Polynomial Filter

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private theorem fittingTerm (T : Module.End F V) {P Q : Submodule F V} (hpq : IsCompl P Q)
    (hp : ∀ x ∈ P, T x ∈ P) (hq : ∀ x ∈ Q, T x ∈ Q)
    {n : ℕ} (hkill : ∀ x ∈ P, (T ^ n) x = 0) (hinj : ∀ x ∈ Q, T x = 0 → x = 0) :
    T.charpoly.natTrailingDegree = finrank F P ∧
      T.charpoly.trailingCoeff = (T.restrict hq).charpoly.coeff 0 := by
  have hn : IsNilpotent (T.restrict hp) := by
    refine ⟨n, ?_⟩
    rw [Module.End.pow_restrict]
    exact LinearMap.ext fun x => Subtype.ext (hkill x x.property)
  have hc : (T.restrict hq).charpoly.coeff 0 ≠ 0 := by
    apply ((LinearMap.not_hasEigenvalue_zero_tfae (T.restrict hq)).out 3 6).mpr
    exact fun x hx => Subtype.ext (hinj x x.property (congrArg Subtype.val hx))
  rw [charpoly_eq_mul_of_isCompl T hpq hp hq, hn.charpoly_eq_X_pow_finrank, mul_comm,
    trailingCoeff, natTrailingDegree_mul_X_pow (LinearMap.charpoly_monic _).ne_zero,
    natTrailingDegree_eq_zero.mpr (.inr hc), coeff_mul_X_pow, zero_add]
  exact ⟨rfl, rfl⟩

omit [FiniteDimensional F V] in
private theorem fittingPreserved {T D : Module.End F V} (h : Commute D T) :
    (∀ x ∈ LinearMap.ker T, D x ∈ LinearMap.ker T) ∧
    (∀ x ∈ LinearMap.range T, D x ∈ LinearMap.range T) := by
  constructor
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← Module.End.mul_apply, h.eq.symm, Module.End.mul_apply, hx, map_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨D x, DFunLike.congr_fun h.eq.symm x⟩

/-- Dimension outside the generalized zero eigenspace, counted via the characteristic polynomial. -/
def kpMovingDimension (T : Module.End F V) : ℕ :=
  finrank F V - T.charpoly.natTrailingDegree

/-- Multiplication by a commuting automorphism preserves the order of vanishing
at zero. Its determinant on the stable image gives the change in leading term there. -/
theorem kpFittingDiscriminant (T D : Module.End F V) (h : Commute D T)
    (hi : Function.Injective D) :
    (D * T).charpoly.natTrailingDegree = T.charpoly.natTrailingDegree ∧
    ∃ (Q : Submodule F V) (hQ : ∀ x ∈ Q, D x ∈ Q),
      finrank F Q = kpMovingDimension T ∧
      (D * T).charpoly.trailingCoeff = (D.restrict hQ).det * T.charpoly.trailingCoeff := by
  obtain ⟨n, hpq, hn⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow T).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨tp, tq⟩ := fittingPreserved ((Commute.refl T).pow_right n)
  obtain ⟨dp, dq⟩ := fittingPreserved (h.pow_right n)
  have tinj : ∀ x ∈ LinearMap.range (T ^ n), T x = 0 → x = 0 := by
    intro x hx he
    apply (Submodule.disjoint_def.mp hpq.disjoint.symm) _ hx
    rw [LinearMap.mem_ker, ← Nat.sub_add_cancel hn, pow_succ, Module.End.mul_apply, he, map_zero]
  obtain ⟨ht, ht'⟩ := fittingTerm T hpq tp tq (n := n) (fun _ hx => hx) tinj
  have dtq : ∀ x ∈ LinearMap.range (T ^ n), (D * T) x ∈ LinearMap.range (T ^ n) :=
    fun x hx => dq _ (tq x hx)
  obtain ⟨hdt, hdt'⟩ := fittingTerm (D * T) hpq (fun x hx => dp _ (tp x hx)) dtq
    (n := n) (by
      intro x hx
      rw [h.mul_pow, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero])
    (fun x hx he => tinj x hx (hi (he.trans (map_zero D).symm)))
  refine ⟨hdt.trans ht.symm, _, dq, ?_, ?_⟩
  · rw [kpMovingDimension, ht, ← Submodule.finrank_add_eq_of_isCompl hpq, Nat.add_sub_cancel_left]
  · rw [ht', hdt']
    apply mul_left_cancel₀ (pow_ne_zero (finrank F (LinearMap.range (T ^ n)))
      (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))
    rw [mul_left_comm _ (D.restrict dq).det, ← LinearMap.det_eq_sign_charpoly_coeff,
      ← LinearMap.det_eq_sign_charpoly_coeff, ← map_mul]
    rfl

end Langlands.KazhdanPatterson
