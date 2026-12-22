import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Quantitative orbit separation by finite group invariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open scoped TensorProduct

variable {k R A G : Type*} [CommRing k] [CommRing R] [CommRing A]
  [Algebra k R] [Algebra k A] [Group G]

/-- Two integral points agree to the indicated valuation depth on the invariant algebra. -/
def InvariantJet (ρ : G →* (A →ₐ[k] A)) (v : AddValuation R (WithTop ℝ))
    (f g : A →ₐ[k] R) (d : WithTop ℝ) : Prop :=
  ∀ a, (∀ u, ρ u a = a) → d ≤ v (f a - g a)

namespace InvariantJet
variable (ρ : G →* (A →ₐ[k] A)) (v : AddValuation R (WithTop ℝ)) (f g : A →ₐ[k] R)

/-- Evaluation after scalar extension at a translate of the point. -/
def translate (u : G) : R ⊗[k] A →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) (f.comp (ρ u)) fun _ _ => Commute.all _ _

@[simp] theorem translate_tmul (u : G) (x : R) (a : A) :
    translate ρ f u (x ⊗ₜ[k] a) = x * f (ρ u a) := rfl

private theorem strict_product [Fintype G] (z : G → R) (d : WithTop ℝ)
    (h : ∀ i, v (z i) < d) : v (∏ i, z i) < Fintype.card G • d := by
  classical
  suffices ∀ s : Finset G, s.Nonempty → v (∏ i ∈ s, z i) < s.card • d from
    this _ Finset.univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using h i
    rw [Finset.prod_insert hi, AddValuation.map_mul, Finset.card_insert_of_notMem hi,
      succ_nsmul, add_comm (s.card • d)]
    exact WithTop.add_lt_add (h i) (ih hs)

variable {ρ v f g}

/-- The orbit sum of an expression with integral coefficients can be tested
using just the original invariant algebra. -/
theorem orbit_sum [Fintype G] {d : WithTop ℝ} (h : InvariantJet ρ v f g d)
    (hv : ∀ x, 0 ≤ v x) (p : R ⊗[k] A) :
    d ≤ v ((∑ u, translate ρ f u p) - ∑ u, translate ρ g u p) := by
  induction p using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, Finset.sum_add_distrib, add_sub_add_comm]
    exact v.map_le_add ha hb
  | tmul x a =>
    have hinv (w : G) : ρ w (∑ u, ρ u a) = ∑ u, ρ u a := by
      rw [map_sum]
      simpa only [map_mul, AlgHom.mul_apply] using
        (Group.mulLeft_bijective w).sum_comp (fun u => ρ u a)
    have he := h _ hinv
    rw [map_sum, map_sum] at he
    simp only [translate_tmul, ← Finset.mul_sum, ← mul_sub, AddValuation.map_mul]
    exact le_trans he (le_add_of_nonneg_left (hv x))

/-- At depth `|G|² d` on invariants a single translate works to depth `d`
on every element of the original algebra. -/
theorem exists_translate [Finite G] {d : WithTop ℝ}
    (h : InvariantJet ρ v f g (Nat.card G • (Nat.card G • d)))
    (hv : ∀ x, 0 ≤ v x) (hG : v (Nat.card G : R) = 0) :
    ∃ w, ∀ a, d ≤ v (g a - f (ρ w a)) := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at h hG
  by_contra! hbad
  choose a ha using hbad
  let b (w : G) := f (ρ w (a w))
  let z (w : G) := g (a w) - b w
  let c := ∏ w, z w
  have hc : v c < Fintype.card G • d := strict_product v z d ha
  let ι := algebraMap R (R ⊗[k] A)
  let q (u : G) := ∏ w, ((1 : R) ⊗ₜ[k] (ρ u (a w)) - ι (b w))
  let p := ∏ u, (ι c - q u)
  have hf (t : G) : translate ρ f t p = ∏ _ : G, c := by
    unfold p
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro u _
    have hz : translate ρ f t (q u) = 0 := by
      unfold q
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (t * u))
      simp [ι, b, AlgHom.mul_apply]
    rw [map_sub, hz, sub_zero, AlgHom.commutes]
    rfl
  have hg (t : G) : translate ρ g t p = 0 := by
    unfold p
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ t⁻¹)
    rw [map_sub, AlgHom.commutes, sub_eq_zero]
    change c = translate ρ g t (q t⁻¹)
    unfold q c
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro w _
    simp [ι, z, ← AlgHom.mul_apply, ← map_mul]
  have hh := h.orbit_sum hv p
  simp only [hf, hg, Finset.sum_const, Finset.card_univ, mul_zero,
    sub_zero, nsmul_eq_mul, AddValuation.map_mul, hG, zero_add] at hh
  exact (strict_product v (fun _ : G => c) _ (fun _ => hc)).not_ge hh

end InvariantJet
end Langlands.Endoscopy.Weighted
