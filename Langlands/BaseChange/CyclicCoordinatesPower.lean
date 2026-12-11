import Langlands.BaseChange.CyclicAlgebraFieldCoordinates

/-! # Cycle coordinates for a generating power of a cyclic algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

variable {F : Type*} [Field F] {E : Type*} [CommRing E] [Algebra F E]
  {L : Type*} [Field L] [Algebra F L]

/-- A power of a cyclic generator with exponent prime to the degree is a cyclic
generator. -/
theorem IsCyclicAlgebra.pow_of_coprime {σ : E ≃ₐ[F] E} {l : ℕ} (h : IsCyclicAlgebra σ l)
    {j : ℕ} (hj : j.Coprime l) : IsCyclicAlgebra (σ ^ j) l := by
  obtain ⟨hfin, hrank, hred, hord, hfix⟩ := h
  have hj' : j.Coprime (orderOf σ) := hord ▸ hj
  refine ⟨hfin, hrank, hred, ?_, fun x hx => hfix x ?_⟩
  · rw [Nat.Coprime.orderOf_pow hj'.symm, hord]
  · obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime hj'
    have hpow : ∀ r : ℕ, ((σ ^ j) ^ r) x = x := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, AlgEquiv.mul_apply, hx, ih]
    rw [← hb]
    exact hpow b

/-- Iterating a wrap relation `ι ∘ σ^N = ψ ∘ ι`. -/
theorem apply_pow_mul_of_wrap {σ : E ≃ₐ[F] E} (ι : E →ₐ[F] L) {N : ℕ} (ψ : L ≃ₐ[F] L)
    (hψ : ∀ x, ι ((σ ^ N) x) = ψ (ι x)) (q : ℕ) (x : E) :
    ι ((σ ^ (N * q)) x) = (ψ ^ q) (ι x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, ih, hψ, pow_succ, AlgEquiv.mul_apply]

/-- Cycle coordinates `x ↦ (ι(σ^i x))_{i ≤ m}` with wrap `ψ` give cycle coordinates for
`σ^j`, with `j` prime to the degree: the same number of coordinates and wrap `ψ^j`. -/
theorem exists_cyclicCoordinates_pow {σ : E ≃ₐ[F] E} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (ι : E →ₐ[F] L) (hι : Function.Surjective ι) {m : ℕ} (c : E ≃ₐ[F] (Fin (m + 1) → L))
    (ψ : L ≃ₐ[F] L) (hc : ∀ (x : E) (i : Fin (m + 1)), c x i = ι ((σ ^ (i : ℕ)) x))
    (hwrap : ∀ x : E, c (σ x) (Fin.last m) = ψ (c x 0)) {j : ℕ} (hj : j.Coprime l) :
    ∃ c' : E ≃ₐ[F] (Fin (m + 1) → L),
      (∀ (x : E) (i : Fin (m + 1)), c' x i = ι (((σ ^ j) ^ (i : ℕ)) x)) ∧
      (∀ (x : E) (i : Fin m), c' ((σ ^ j) x) i.castSucc = c' x i.succ) ∧
      (∀ x : E, c' ((σ ^ j) x) (Fin.last m) = (ψ ^ j) (c' x 0)) := by
  have hψ (x : E) : ι ((σ ^ (m + 1)) x) = ψ (ι x) := by
    have h₁ := hwrap x
    rw [hc, hc] at h₁
    simpa only [Fin.val_last, Fin.val_zero, pow_zero, AlgEquiv.one_apply, ← AlgEquiv.mul_apply,
      ← pow_succ] using h₁
  obtain ⟨m', f', c', τ', -, -, hc', hshift', hwrap'⟩ :=
    exists_cyclicCoordinates (hσ.pow_of_coprime hj) hι
  have hfinE : Module.Finite F E := hσ.1
  have hfinL : Module.Finite F L := Module.Finite.of_surjective ι.toLinearMap hι
  have hrank (N : ℕ) (e : E ≃ₐ[F] (Fin N → L)) :
      Module.finrank F E = N * Module.finrank F L := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpos : 0 < Module.finrank F L := Module.finrank_pos
  have hmm : m' = m := by
    have h := (hrank _ c').symm.trans (hrank _ c)
    have := Nat.eq_of_mul_eq_mul_right hpos h
    omega
  subst hmm
  refine ⟨c', hc', hshift', fun x => ?_⟩
  rw [hwrap']
  congr 1
  apply AlgEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := hι y
  have hτ : ι (((σ ^ j) ^ (m' + 1)) z) = τ' (ι z) := by
    have h₁ := hwrap' z
    rw [hc', hc'] at h₁
    simpa only [Fin.val_last, Fin.val_zero, pow_zero, AlgEquiv.one_apply,
      ← AlgEquiv.mul_apply, ← pow_succ] using h₁
  rw [← hτ, ← pow_mul, mul_comm, apply_pow_mul_of_wrap ι ψ hψ]
