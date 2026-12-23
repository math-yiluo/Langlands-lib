import Langlands.Endoscopy.Weighted.DiagonalFibreAction

/-! # Descent of prescribed jets on the marked fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField PowerSeries

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {P : DiagonalPencil k K n} {s : Bool}

namespace FibrePoint

/-- Functions on the split fibre descending under arithmetic Frobenius. -/
def Rational (y : P.FibrePoint s → K) : Prop :=
  ∀ o, y (o.conjugate (arithmetic k K)) = arithmetic k K (y o)

theorem Rational.galois {y : P.FibrePoint s → K} (hy : Rational y)
    (σ : Gal(K/k)) (o : P.FibrePoint s) : y (o.conjugate σ) = σ (y o) := by
  obtain ⟨i, rfl⟩ := arithmetic_generates k K σ
  generalize i.val = m
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', conjugate_mul, hy _, ih, AlgEquiv.mul_apply]

private theorem separate (o r : P.FibrePoint s) (hne : o ≠ r) :
    ∃ a : P.Patch s, o.val a = 1 ∧ r.val a = 0 := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt (ext (o := o) (o' := r)) hne)
  refine ⟨(x - algebraMap K _ (r.val x)) * algebraMap K _ (o.val x - r.val x)⁻¹, ?_, ?_⟩
  · simp [mul_inv_cancel₀ (sub_ne_zero.mpr hx)]
  · simp

private theorem delta (o : P.FibrePoint s) :
    ∃ a : P.Patch s, o.val a = 1 ∧ ∀ r : P.FibrePoint s, r ≠ o → r.val a = 0 := by
  classical
  let := Fintype.ofFinite (P.FibrePoint s)
  choose! a ha hb using fun r (h : r ≠ o) => separate o r h.symm
  refine ⟨∏ r ∈ Finset.univ.erase o, a r, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun r hr => ha r (Finset.ne_of_mem_erase hr)
  · intro r h
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (hb r h)

/-- Interpolate independently at the distinct split points. -/
theorem interpolate (y : P.FibrePoint s → K) :
    ∃ a : P.Patch s, ∀ o : P.FibrePoint s, o.val a = y o := by
  classical
  let := Fintype.ofFinite (P.FibrePoint s)
  choose a ha hb using (delta (P := P) (s := s))
  refine ⟨∑ o, algebraMap K _ (y o) * a o, fun o => ?_⟩
  rw [map_sum, Finset.sum_eq_single o]
  · simp [ha]
  · intro r _ h
    simp [hb r o h.symm]
  · simp

/-- Project a split interpolant to the fixed ring using a scalar of trace one. -/
theorem Rational.interpolate {y : P.FibrePoint s → K} (hy : Rational y) :
    ∃ a : P.rationalPatch s, ∀ o : P.FibrePoint s, o.val a.val = y o := by
  obtain ⟨a, ha⟩ := FibrePoint.interpolate y
  obtain ⟨c, hc⟩ := Algebra.trace_surjective k K 1
  refine ⟨(P.descent s).trace (algebraMap K _ c * a), fun o => ?_⟩
  have ht (σ : Gal(K/k)) : o.val (P.transport s σ a) = y o := by
    have h := (o.conjugate σ⁻¹).conjugate_transport σ a
    rwa [← conjugate_mul, mul_inv_cancel, conjugate_one, ha, hy.galois,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
  change o.val (∑ σ : Gal(K/k), P.transport s σ (algebraMap K _ c * a)) = y o
  simp only [map_sum, map_mul, transport_base, AlgHom.commutes, ht]
  change (∑ σ : Gal(K/k), σ c * y o) = y o
  rw [← Finset.sum_mul, ← trace_eq_sum_automorphisms, hc, map_one, one_mul]

end FibrePoint

variable (P s) [NeZero n]

/-- Simultaneous evaluation at every split branch through order strictly below `N`. -/
def jet (N : ℕ) : P.rationalPatch s →ₗ[k] (Fin N → P.FibrePoint s → K) :=
  LinearMap.pi fun j => LinearMap.pi fun o => o.atOrder j.val

theorem jet_apply (N : ℕ) (x : P.rationalPatch s) (j : Fin N) (o : P.FibrePoint s) :
    P.jet s N x j o = o.atOrder j.val x := rfl

theorem rational_jet (N : ℕ) (x : P.rationalPatch s) (j : Fin N) :
    FibrePoint.Rational (P.jet s N x j) := fun o => o.conjugate_atOrder _ _ _

/-- Correct the next coefficient without disturbing earlier ones. -/
theorem exists_jet (N : ℕ) (y : Fin N → P.FibrePoint s → K)
    (hy : ∀ j, FibrePoint.Rational (y j)) : ∃ x, P.jet s N x = y := by
  induction N with
  | zero => exact ⟨0, funext fun j => j.elim0⟩
  | succ N ih =>
    obtain ⟨x, hx⟩ := ih (fun j => y j.castSucc) fun j => hy _
    have hr : FibrePoint.Rational (y (Fin.last N) - P.jet s (N+1) x (Fin.last N)) := by
      intro o
      simp only [Pi.sub_apply, hy _ o, rational_jet P s _ x _ o, map_sub]
    obtain ⟨a, ha⟩ := hr.interpolate
    refine ⟨x + P.parameter s ^ N * a, ?_⟩
    funext j o
    rw [jet_apply, map_add, FibrePoint.atOrder_apply _ _ (_ * _), map_mul, map_pow,
      FibrePoint.series_parameter, coeff_X_pow_mul']
    by_cases hj : N ≤ j.val
    · have he : j = Fin.last N := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) hj)
      subst j
      simp only [Fin.val_last, le_refl, ite_true, Nat.sub_self, coeff_zero_eq_constantCoeff,
        FibrePoint.constantCoeff_series, ha, Pi.sub_apply, jet_apply, add_sub_cancel]
    · rw [ite_eq_right hj, add_zero]
      exact congrFun (congrFun hx ⟨j.val, Nat.lt_of_not_ge hj⟩) o

theorem mem_range_jet_iff (N : ℕ) (y : Fin N → P.FibrePoint s → K) :
    y ∈ LinearMap.range (P.jet s N) ↔ ∀ j, FibrePoint.Rational (y j) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact P.rational_jet s N x
  · exact P.exists_jet s N y

end Langlands.Endoscopy.Weighted.DiagonalPencil
