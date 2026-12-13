import Langlands.Algebra.PTorsionHopf.PrimitiveMonomials
import Mathlib.RingTheory.Derivation.Basic

/-! # Reduced monomials over the constants of coordinate derivations -/

noncomputable section

namespace Langlands.Algebra.PTorsionHopf

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {r : ℕ}
  (p : ℕ) [CharP k p]

private theorem eigen_sum_zero {E : Fin r → A →ₗ[k] A} (s : Finset (Fin r → Fin p))
    (v : (Fin r → Fin p) → A)
    (hv : ∀ i γ, E i (v γ) = ((γ i : ℕ) : k) • v γ)
    (hs : ∑ γ ∈ s, v γ = 0) : ∀ δ ∈ s, v δ = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    intro δ hδ
    by_cases h : ∀ γ ∈ s, γ = δ
    · rwa [Finset.sum_eq_single_of_mem δ hδ (fun γ hγ hne => (hne (h γ hγ)).elim)] at hs
    push Not at h
    obtain ⟨γ, hγ, hne⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let w := fun ρ : Fin r → Fin p => (((ρ i : ℕ) : k) - ((γ i : ℕ) : k)) • v ρ
    have hw : ∀ j ρ, E j (w ρ) = ((ρ j : ℕ) : k) • w ρ := by
      intro j ρ
      dsimp only [w]
      rw [map_smul, hv, smul_comm]
    have he : ∑ ρ ∈ s.erase γ, w ρ = 0 := by
      rw [Finset.sum_erase _ (by simp [w] : w γ = 0)]
      simp only [w, sub_smul, ← hv i, Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum,
        hs, map_zero, smul_zero, sub_zero]
    have hz := ih _ (Finset.erase_ssubset hγ) w hw he δ (Finset.mem_erase.mpr ⟨hne.symm, hδ⟩)
    have hd : ((δ i : ℕ) : k) ≠ ((γ i : ℕ) : k) := fun h => hi (Fin.ext
      (CharP.natCast_injOn_Iio k p (γ i).isLt (δ i).isLt h.symm))
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hd)

variable {b : Fin r → A} (D : Fin r → Derivation k A A)
  (hD : ∀ i j, D i (b j) = if i = j then 1 else 0)

/-- The subalgebra of elements killed by all the specified derivations. -/
def differentialConstants : Subalgebra k A where
  carrier := {x | ∀ i, D i x = 0}
  add_mem' hx hy i := by rw [map_add, hx i, hy i, add_zero]
  zero_mem' i := map_zero _
  one_mem' i := Derivation.map_one_eq_zero _
  mul_mem' hx hy i := by rw [Derivation.leibniz, hx i, hy i, smul_zero, smul_zero, add_zero]
  algebraMap_mem' c i := Derivation.map_algebraMap _ _

omit [CharP k p] in
include hD in
private theorem off_diagonal (i : Fin r) (s : Finset (Fin r)) (hi : i ∉ s)
    (γ : Fin r → Fin p) : D i (∏ j ∈ s, b j ^ (γ j : ℕ)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [Finset.prod_insert hj, Derivation.leibniz, ih hi.2, Derivation.leibniz_pow,
      hD, ite_eq_right hi.1, smul_zero, smul_zero, smul_zero, smul_zero, add_zero]

private theorem cancel_power (d : Derivation k A A) (x y : A) (hx : d x = 1) (hy : d y = 0)
    (n : ℕ) (hn : n < p) (h : x ^ n * y = 0) : y = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have he := congrArg d h
    simp only [Derivation.leibniz, hy, mul_zero, zero_add, Derivation.leibniz_pow, hx,
      smul_eq_mul, mul_one, smul_mul_assoc, mul_comm y, map_zero, Nat.add_sub_cancel] at he
    rw [← Nat.cast_smul_eq_nsmul k] at he
    have hn0 : ((n + 1 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hn
    exact ih (by omega) ((smul_eq_zero.mp he).resolve_left hn0)

include hD in
private theorem cancel_prod (γ : Fin r → Fin p) (s : Finset (Fin r))
    (c : A) (hc : ∀ i, D i c = 0) (he : c * (∏ j ∈ s, b j ^ (γ j : ℕ)) = 0) : c = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_left_comm] at he
    apply ih
    exact cancel_power p (D i) (b i) _ (by simp [hD])
      (by rw [Derivation.leibniz, off_diagonal p D hD i s hi γ, hc, smul_zero, smul_zero, add_zero])
      _ (γ i).isLt he

omit [CharP k p] in
include hD in
private theorem euler_prod (γ : Fin r → Fin p) (c : A) (hc : ∀ i, D i c = 0)
    (i : Fin r) : b i * D i (c * reducedMonomial p b γ) =
      ((γ i : ℕ) : k) • (c * reducedMonomial p b γ) := by
  let t := ∏ j ∈ Finset.univ.erase i, b j ^ (γ j : ℕ)
  have ht : D i t = 0 := off_diagonal p D hD i _ (Finset.notMem_erase i _) γ
  have he : reducedMonomial p b γ = b i ^ (γ i : ℕ) * t :=
    (Finset.mul_prod_erase Finset.univ (fun j => b j ^ (γ j : ℕ)) (Finset.mem_univ i)).symm
  rw [he, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz, ht, smul_zero,
    zero_add, Derivation.leibniz_pow, hD, ite_eq_left rfl, Nat.cast_smul_eq_nsmul]
  cases (γ i : ℕ) with
  | zero => simp
  | succ n =>
    simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel, mul_smul_comm, pow_succ]
    congr 1
    ring

include hD in
/-- Coordinate derivations give independence over any subalgebra they annihilate. -/
theorem linearIndependent_reducedMonomial_of_derivations (S : Subalgebra k A)
    (hS : S ≤ differentialConstants D) : LinearIndependent S (reducedMonomial p b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc γ
  let E := fun i => (LinearMap.mul k A (b i)).comp (D i).toLinearMap
  let v := fun δ => (c δ : A) * reducedMonomial p b δ
  have hv : ∀ i δ, E i (v δ) = ((δ i : ℕ) : k) • v δ :=
    fun i δ => euler_prod p D hD δ _ (hS (c δ).property) i
  have he : ∑ δ ∈ Finset.univ, v δ = 0 := hc
  have hz := eigen_sum_zero p Finset.univ v hv he γ (Finset.mem_univ _)
  exact Subtype.ext (cancel_prod p D hD γ Finset.univ _ (hS (c γ).property) hz)

theorem pow_mem_differentialConstants (x : A) : x ^ p ∈ differentialConstants D := by
  intro i
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]

end Langlands.Algebra.PTorsionHopf
