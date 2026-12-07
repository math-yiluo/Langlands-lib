import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermAnalysis
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-!
# Holomorphy of a normalized Weyl sum

The function-theoretic part of the holomorphy of the normalized constant term of the
Kazhdan–Patterson Eisenstein series. `exists_differentiableOn_normalizedWeylSum` shows that a
sum `CT = ∑_w ht_w M_w` over the permutations of `Fin r`, multiplied by
`∏_p Λ_p(1 + n(νᵢ - νⱼ))` over the positive roots `p = (i, j)`, agrees near `ν₀` with a
holomorphic function, given: the normalization of each `M_w` by the functions `Λ_q` of the roots
in a set `N w`, the local form of the `Λ_p` near `ν₀` (at most simple poles along the hyperplanes
of the active roots), and the opposite values of the terms for `w` and `w s_p` on the hyperplane
of an active root `p`. The proof evaluates the normalized sum at generic points of each hyperplane,
reached along `divisorDirection`, and divides by the root forms with
`exists_differentiableOn_prod_mul_eq_of_vanishes_on_roots`.
-/

noncomputable section

open Filter Topology Set

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.NormalizedConstantTerm

/-- The positive roots `(i, j)`, `i < j`, of `GL_r`. -/
def posRoots (r : ℕ) : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.1 < p.2)

theorem mem_posRoots {r : ℕ} {p : Fin r × Fin r} : p ∈ posRoots r ↔ p.1 < p.2 := by
  simp [posRoots]

variable {r : ℕ}

/-- There is a dense set of parameters `ν` at which each `Λ_p` for a positive root `p = (i, j)`
is analytic at `n(νᵢ - νⱼ)` and `1 + n(νᵢ - νⱼ)`, and the root forms
`n((νᵢ - νⱼ) - (ν₀ᵢ - ν₀ⱼ))` for `p ∈ S` are nonzero. -/
theorem dense_good (n : ℕ) (hn : n ≠ 0) (ν₀ : Fin r → ℂ) (Λ : Fin r × Fin r → ℂ → ℂ)
    (hΛmero : ∀ p ∈ posRoots r, MeromorphicOn (Λ p) Set.univ)
    (hΛne : ∀ p ∈ posRoots r, ∀ a, ¬ ∀ᶠ s in 𝓝[≠] a, Λ p s = 0) (S : Finset (Fin r × Fin r))
    (hS : S ⊆ posRoots r) :
    Dense {ν : Fin r → ℂ | (∀ p ∈ posRoots r,
        AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))) ∧
      ∀ p ∈ S, (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0} := by
  intro x
  set v := genericDirection r
  have hv : ∀ p ∈ posRoots r, (n : ℂ) * (v p.1 - v p.2) ≠ 0 := fun p hp =>
    genericDirection_sub_ne_zero n hn (mem_posRoots.mp hp).ne
  have htend : Tendsto (fun t : ℂ => x + t • v) (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
    have hc : Continuous (fun t : ℂ => x + t • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htend
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ p ∈ posRoots r,
      AnalyticAt ℂ (Λ p) ((n : ℂ) * ((x + t • v) p.1 - (x + t • v) p.2)) ∧
        AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * ((x + t • v) p.1 - (x + t • v) p.2)) := by
    rw [Filter.eventually_all_finset]
    intro p hp
    filter_upwards [eventually_root_line n p x v (hv p hp) 0 (hΛmero p hp) (hΛne p hp),
      eventually_root_line n p x v (hv p hp) 1 (hΛmero p hp) (hΛne p hp)] with t h0 h1
    exact ⟨by simpa only [zero_add] using h0.1, h1.1⟩
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ p ∈ S,
      (n : ℂ) * (((x + t • v) p.1 - (x + t • v) p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro p hp
    exact eventually_rootForm_ne_zero n p ν₀ x v (hv p (hS hp))
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨ht1, ht2⟩

/-- A sum over the permutations whose terms for `w` and `w s` are opposite vanishes. -/
theorem sum_eq_zero_of_add_mul_swap {r : ℕ} (s : Equiv.Perm (Fin r))
    (a : Equiv.Perm (Fin r) → ℂ) (ha : ∀ w, a w + a (w * s) = 0) : ∑ w, a w = 0 := by
  have h1 : ∑ w, a (w * s) = ∑ w, a w := Equiv.sum_comp (Equiv.mulRight s) a
  have h2 : ∑ w, (a w + a (w * s)) = 0 := Finset.sum_eq_zero fun w _ => ha w
  rw [Finset.sum_add_distrib, h1] at h2
  have h3 : (2 : ℂ) * ∑ w, a w = 0 := by rw [two_mul]; exact h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- An affine root expression is analytic. -/
theorem analyticAt_root {r : ℕ} (n : ℕ) (p : Fin r × Fin r) (c : ℂ) (ν : Fin r → ℂ) :
    AnalyticAt ℂ (fun ν : Fin r → ℂ => c + (n : ℂ) * (ν p.1 - ν p.2)) ν := by
  have h1 : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν p.1) ν :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.1).analyticAt ν
  have h2 : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν p.2) ν :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.2).analyticAt ν
  exact analyticAt_const.add (analyticAt_const.mul (h1.sub h2))

/-- A linear root expression is analytic. -/
theorem analyticAt_root' {r : ℕ} (n : ℕ) (p : Fin r × Fin r) (ν : Fin r → ℂ) :
    AnalyticAt ℂ (fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2)) ν := by
  simpa only [zero_add] using analyticAt_root n p 0 ν

section Algebra

variable {ι : Type*} [DecidableEq ι]

/-- Normalizing one term of the Weyl sum: if `A Λ₁ = E₁` on `R`, `A Λ₀ = E₀` on `N ⊆ R` and
`(∏_N Λ₁) m = (∏_N Λ₀) h`, then `(∏_R A)(∏_R Λ₁) m = (∏_{R \ N} E₁)(∏_N E₀) h`. -/
theorem prod_mul_prod_mul_eq {R N : Finset ι} (hN : N ⊆ R) (A Λ₁ Λ₀ E₁ E₀ : ι → ℂ) (m h : ℂ)
    (h₁ : ∀ q ∈ R, A q * Λ₁ q = E₁ q) (h₀ : ∀ q ∈ N, A q * Λ₀ q = E₀ q)
    (hm : (∏ q ∈ N, Λ₁ q) * m = (∏ q ∈ N, Λ₀ q) * h) :
    (∏ q ∈ R, A q) * (∏ q ∈ R, Λ₁ q) * m = (∏ q ∈ R \ N, E₁ q) * (∏ q ∈ N, E₀ q) * h := by
  have e₁ : ∏ q ∈ R \ N, E₁ q = (∏ q ∈ R \ N, A q) * ∏ q ∈ R \ N, Λ₁ q := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq => (h₁ q (Finset.mem_sdiff.mp hq).1).symm
  have e₀ : ∏ q ∈ N, E₀ q = (∏ q ∈ N, A q) * ∏ q ∈ N, Λ₀ q := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq => (h₀ q hq).symm
  rw [← Finset.prod_sdiff hN, ← Finset.prod_sdiff (f := Λ₁) hN, e₁, e₀]
  linear_combination ((∏ q ∈ R \ N, A q) * (∏ q ∈ N, A q) * ∏ q ∈ R \ N, Λ₁ q) * hm

/-- With nonvanishing `E₁`, the normalized term is `∏_R E₁` times `(∏_N E₀ / ∏_N E₁) h`. -/
theorem prod_sdiff_mul_prod_mul_eq {R N : Finset ι} (hN : N ⊆ R) (E₁ E₀ : ι → ℂ) (h : ℂ)
    (hE : ∀ q ∈ N, E₁ q ≠ 0) :
    (∏ q ∈ R \ N, E₁ q) * (∏ q ∈ N, E₀ q) * h =
      (∏ q ∈ R, E₁ q) * ((∏ q ∈ N, E₀ q) / (∏ q ∈ N, E₁ q) * h) := by
  have hne : ∏ q ∈ N, E₁ q ≠ 0 := Finset.prod_ne_zero_iff.mpr hE
  rw [← Finset.prod_sdiff hN]
  field_simp

omit [DecidableEq ι] in
/-- From `A Λ₁ = E₁`, `A Λ₀ = E₀` on `N` and `(∏_N Λ₁) m = (∏_N Λ₀) h` with `∏_N E₁ ≠ 0`,
`m = (∏_N E₀ / ∏_N E₁) h`. -/
theorem eq_div_mul_of_prod {N : Finset ι} (A Λ₁ Λ₀ E₁ E₀ : ι → ℂ) (m h : ℂ)
    (h₁ : ∀ q ∈ N, A q * Λ₁ q = E₁ q) (h₀ : ∀ q ∈ N, A q * Λ₀ q = E₀ q)
    (hm : (∏ q ∈ N, Λ₁ q) * m = (∏ q ∈ N, Λ₀ q) * h) (hE : ∀ q ∈ N, E₁ q ≠ 0) :
    m = (∏ q ∈ N, E₀ q) / (∏ q ∈ N, E₁ q) * h := by
  have hne : ∏ q ∈ N, E₁ q ≠ 0 := Finset.prod_ne_zero_iff.mpr hE
  have e₁ : ∏ q ∈ N, E₁ q = (∏ q ∈ N, A q) * ∏ q ∈ N, Λ₁ q := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq => (h₁ q hq).symm
  have e₀ : ∏ q ∈ N, E₀ q = (∏ q ∈ N, A q) * ∏ q ∈ N, Λ₀ q := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq => (h₀ q hq).symm
  rw [div_mul_eq_mul_div, eq_div_iff hne, e₁, e₀]
  linear_combination (∏ q ∈ N, A q) * hm

end Algebra

/-- The set of `dense_good` is open. -/
theorem isOpen_good (n : ℕ) (ν₀ : Fin r → ℂ) (Λ : Fin r × Fin r → ℂ → ℂ)
    (S : Finset (Fin r × Fin r)) :
    IsOpen {ν : Fin r → ℂ | (∀ p ∈ posRoots r,
        AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))) ∧
      ∀ p ∈ S, (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ν ⟨h1, h2⟩
  have e1 : ∀ᶠ ν' in 𝓝 ν, ∀ p ∈ posRoots r,
      AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν' p.1 - ν' p.2)) ∧
        AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν' p.1 - ν' p.2)) := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have ha := ((analyticAt_root' n p ν).continuousAt.tendsto.eventually
      (h1 p hp).1.eventually_analyticAt)
    have hb := ((analyticAt_root n p 1 ν).continuousAt.tendsto.eventually
      (h1 p hp).2.eventually_analyticAt)
    exact ha.and hb
  have e2 : ∀ᶠ ν' in 𝓝 ν, ∀ p ∈ S,
      (n : ℂ) * ((ν' p.1 - ν' p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have hc : ContinuousAt (fun ν' : Fin r → ℂ =>
        (n : ℂ) * ((ν' p.1 - ν' p.2) - (ν₀ p.1 - ν₀ p.2))) ν := by fun_prop
    exact hc.eventually_ne (h2 p hp)
  exact e1.and e2

/-- The direction along the hyperplane `νᵢ = νⱼ + const` of a root `(i, j)` given by
`k ↦ k` for `k ≠ j` and `j ↦ i`. -/
def divisorDirection {r : ℕ} (p : Fin r × Fin r) : Fin r → ℂ :=
  fun k => ((if k = p.2 then (p.1 : ℕ) else (k : ℕ) : ℕ) : ℂ)

theorem divisorDirection_sub_self {r : ℕ} (p : Fin r × Fin r) (hp : p.1 < p.2) :
    divisorDirection p p.1 - divisorDirection p p.2 = 0 := by
  simp [divisorDirection, hp.ne]

theorem divisorDirection_sub_ne_zero {r : ℕ} (n : ℕ) (hn : n ≠ 0) {p q : Fin r × Fin r}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hqp : q ≠ p) :
    (n : ℂ) * (divisorDirection p q.1 - divisorDirection p q.2) ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.mpr hn) ?_
  rw [sub_ne_zero]
  unfold divisorDirection
  rw [Ne, Nat.cast_inj]
  have hpv : (p.1 : ℕ) < p.2 := hp
  have hqv : (q.1 : ℕ) < q.2 := hq
  by_cases ha : q.1 = p.2
  · have hb : q.2 ≠ p.2 := fun h => hq.ne (ha.trans h.symm)
    rw [ite_eq_left ha, ite_eq_right hb]
    have : (p.2 : ℕ) = q.1 := by rw [ha]
    omega
  · rw [ite_eq_right ha]
    by_cases hb : q.2 = p.2
    · rw [ite_eq_left hb]
      intro h
      apply hqp
      exact Prod.ext (Fin.ext h) hb
    · rw [ite_eq_right hb]
      omega

open Classical in
/-- **Holomorphy of a normalized Weyl sum.** For positive roots `p = (i,j)`, let `Λ_p` be
meromorphic on `ℂ` with nonzero meromorphic germs. Write `z_p(ν) = n(νᵢ - νⱼ)` for `n ≠ 0`,
`L_p = z_p - z_p(ν₀)`, and `e_p = 1` for active roots and `0` otherwise. On the open set `W`,
the analytic representatives `c1 p (1 + z_p)` and `c0 p (z_p)` agree with
`L_p ^ e_p * Λ_p(1 + z_p)` and `L_p ^ e_p * Λ_p(z_p)` where `Λ_p` is analytic at the respective
arguments. For active `p` the shifted coefficient `c1 p (1 + z_p(ν₀))` is nonzero.

The `M_w` are continuous on the dense open set `DM` and the heights `ht_w` are entire.
On `W ∩ DM` where both sets of L-values for roots in `N w` are analytic, the continued
operators satisfy the cross-multiplied normalization
`(∏_{q ∈ N w} Λ_q(1 + z_q)) M_w = (∏_{q ∈ N w} Λ_q(z_q)) hw_w`,
with `N w` a set of positive roots and `hw_w` holomorphic on `W`. At a point of `W` on the
hyperplane of an active root `p`, the height-weighted values of any analytic representatives
agreeing locally on `DM` with `M_w` and `M_{w s_p}` sum to zero.

Suppose `CT` is continuous on an open set `U` and equals `∑_w ht_w M_w` on `U ∩ DM`.
Then `(∏_p Λ_p(1 + z_p)) CT` agrees with a function holomorphic on `W` at every point
of `W ∩ U` where each `Λ_p` is analytic at `1 + z_p`. -/
theorem exists_differentiableOn_normalizedWeylSum (n : ℕ) (hn : n ≠ 0) (ν₀ : Fin r → ℂ)
    (Λ : Fin r × Fin r → ℂ → ℂ)
    (hΛmero : ∀ p ∈ posRoots r, MeromorphicOn (Λ p) Set.univ)
    (hΛne : ∀ p ∈ posRoots r, ∀ a, ¬ ∀ᶠ s in 𝓝[≠] a, Λ p s = 0)
    (act : Fin r × Fin r → Prop) (c1 c0 : Fin r × Fin r → ℂ → ℂ)
    (W : Set (Fin r → ℂ)) (hW : IsOpen W)
    (hc1 : ∀ p ∈ posRoots r, ∀ ν ∈ W, AnalyticAt ℂ (c1 p) (1 + (n : ℂ) * (ν p.1 - ν p.2)))
    (hc0 : ∀ p ∈ posRoots r, ∀ ν ∈ W, AnalyticAt ℂ (c0 p) ((n : ℂ) * (ν p.1 - ν p.2)))
    (he1 : ∀ p ∈ posRoots r, ∀ ν ∈ W, AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2)) →
      ((n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2))) ^ (if act p then 1 else 0) *
        Λ p (1 + (n : ℂ) * (ν p.1 - ν p.2)) = c1 p (1 + (n : ℂ) * (ν p.1 - ν p.2)))
    (he0 : ∀ p ∈ posRoots r, ∀ ν ∈ W, AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν p.1 - ν p.2)) →
      ((n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2))) ^ (if act p then 1 else 0) *
        Λ p ((n : ℂ) * (ν p.1 - ν p.2)) = c0 p ((n : ℂ) * (ν p.1 - ν p.2)))
    (hact : ∀ p ∈ posRoots r, act p → c1 p (1 + (n : ℂ) * (ν₀ p.1 - ν₀ p.2)) ≠ 0)
    (M : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ) (DM : Set (Fin r → ℂ)) (hDM : IsOpen DM)
    (hDMd : Dense DM) (hM : ∀ w, ContinuousOn (M w) DM)
    (N : Equiv.Perm (Fin r) → Finset (Fin r × Fin r)) (hN : ∀ w, N w ⊆ posRoots r)
    (hw : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ) (hhw : ∀ w, DifferentiableOn ℂ (hw w) W)
    (hGA : ∀ w, ∀ ν ∈ W ∩ DM, (∀ q ∈ N w, AnalyticAt ℂ (Λ q) ((n : ℂ) * (ν q.1 - ν q.2)) ∧
        AnalyticAt ℂ (Λ q) (1 + (n : ℂ) * (ν q.1 - ν q.2))) →
      (∏ q ∈ N w, Λ q (1 + (n : ℂ) * (ν q.1 - ν q.2))) * M w ν =
        (∏ q ∈ N w, Λ q ((n : ℂ) * (ν q.1 - ν q.2))) * hw w ν)
    (ht : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ) (hht : ∀ w, Differentiable ℂ (ht w))
    (hpair : ∀ p ∈ posRoots r, act p → ∀ w, ∀ ν' ∈ W, ν' p.1 - ν' p.2 = ν₀ p.1 - ν₀ p.2 →
      ∀ c₁ c₂ : (Fin r → ℂ) → ℂ, AnalyticAt ℂ c₁ ν' → AnalyticAt ℂ c₂ ν' →
      (∀ᶠ ν in 𝓝 ν', ν ∈ DM → M w ν = c₁ ν) →
      (∀ᶠ ν in 𝓝 ν', ν ∈ DM → M (w * Equiv.swap p.1 p.2) ν = c₂ ν) →
      ht w ν' * c₁ ν' + ht (w * Equiv.swap p.1 p.2) ν' * c₂ ν' = 0)
    (U : Set (Fin r → ℂ)) (hU : IsOpen U) (CT : (Fin r → ℂ) → ℂ) (hCT : ContinuousOn CT U)
    (hexp : ∀ ν ∈ U ∩ DM, CT ν = ∑ w, ht w ν * M w ν) :
    ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h W ∧ ∀ ν ∈ W ∩ U,
      (∀ p ∈ posRoots r, AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))) →
      (∏ p ∈ posRoots r, Λ p (1 + (n : ℂ) * (ν p.1 - ν p.2))) * CT ν = h ν := by
  -- abbreviations
  obtain ⟨L, hL⟩ : ∃ L : Fin r × Fin r → (Fin r → ℂ) → ℂ,
      L = fun p ν => (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) := ⟨_, rfl⟩
  obtain ⟨e1, he1d⟩ : ∃ e1 : Fin r × Fin r → (Fin r → ℂ) → ℂ,
      e1 = fun p ν => c1 p (1 + (n : ℂ) * (ν p.1 - ν p.2)) := ⟨_, rfl⟩
  obtain ⟨e0, he0d⟩ : ∃ e0 : Fin r × Fin r → (Fin r → ℂ) → ℂ,
      e0 = fun p ν => c0 p ((n : ℂ) * (ν p.1 - ν p.2)) := ⟨_, rfl⟩
  set R := posRoots r with hR
  set S := R.filter act with hS
  have hSR : S ⊆ R := Finset.filter_subset _ _
  -- analyticity of the pieces
  have he1an : ∀ p ∈ R, ∀ ν ∈ W, AnalyticAt ℂ (e1 p) ν := by
    intro p hp ν hν
    rw [he1d]
    exact AnalyticAt.comp (g := c1 p) (f := fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν p.1 - ν p.2))
      (hc1 p hp ν hν) (analyticAt_root n p 1 ν)
  have he0an : ∀ p ∈ R, ∀ ν ∈ W, AnalyticAt ℂ (e0 p) ν := by
    intro p hp ν hν
    rw [he0d]
    exact AnalyticAt.comp (g := c0 p) (f := fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2))
      (hc0 p hp ν hν) (analyticAt_root' n p ν)
  have hhwan : ∀ w, ∀ ν ∈ W, AnalyticAt ℂ (hw w) ν := fun w ν hν =>
    Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn hW (hhw w) hν
  have hhtan : ∀ w ν, AnalyticAt ℂ (ht w) ν := fun w ν =>
    Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn isOpen_univ
      (hht w).differentiableOn (Set.mem_univ ν)
  -- the normalized Weyl sum
  obtain ⟨F, hFd⟩ : ∃ F : (Fin r → ℂ) → ℂ, F = fun ν => ∑ w,
      (∏ q ∈ R \ N w, e1 q ν) * (∏ q ∈ N w, e0 q ν) * hw w ν * ht w ν := ⟨_, rfl⟩
  have hFan : ∀ ν ∈ W, AnalyticAt ℂ F ν := by
    intro ν hν
    rw [hFd]
    refine Finset.analyticAt_fun_sum _ fun w _ => ?_
    refine (((Finset.analyticAt_fun_prod _ fun q hq => ?_).mul
      (Finset.analyticAt_fun_prod _ fun q hq => ?_)).mul (hhwan w ν hν)).mul (hhtan w ν)
    · exact he1an q (Finset.mem_sdiff.mp hq).1 ν hν
    · exact he0an q (hN w hq) ν hν
  -- the product of the root forms of the active roots
  have hLord : ∀ ν, ∏ p ∈ R, L p ν ^ (if act p then 1 else 0) = ∏ p ∈ S, L p ν := by
    intro ν
    rw [hS, Finset.prod_filter]
    exact Finset.prod_congr rfl fun p _ => by split_ifs <;> simp
  -- the normalization of each term of the Weyl sum
  have hA : ∀ ν ∈ W ∩ U ∩ DM, (∀ p ∈ R, AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
      AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))) →
      (∏ p ∈ S, L p ν) * ((∏ p ∈ R, Λ p (1 + (n : ℂ) * (ν p.1 - ν p.2))) * CT ν) = F ν := by
    rintro ν ⟨⟨hνW, hνU⟩, hνD⟩ han
    rw [← hLord, hexp ν ⟨hνU, hνD⟩, Finset.mul_sum, Finset.mul_sum, hFd]
    refine Finset.sum_congr rfl fun w _ => ?_
    have key := prod_mul_prod_mul_eq (hN w) (fun p => L p ν ^ (if act p then 1 else 0))
      (fun p => Λ p (1 + (n : ℂ) * (ν p.1 - ν p.2))) (fun p => Λ p ((n : ℂ) * (ν p.1 - ν p.2)))
      (fun p => e1 p ν) (fun p => e0 p ν) (M w ν) (hw w ν)
      (fun q hq => by simp only [hL, he1d]; exact he1 q hq ν hνW (han q hq).2)
      (fun q hq => by simp only [hL, he0d]; exact he0 q (hN w hq) ν hνW (han q (hN w hq)).1)
      (hGA w ν ⟨hνW, hνD⟩ fun q hq => han q (hN w hq))
    calc (∏ p ∈ R, L p ν ^ (if act p then 1 else 0)) *
          ((∏ p ∈ R, Λ p (1 + (n : ℂ) * (ν p.1 - ν p.2))) * (ht w ν * M w ν))
        = ((∏ p ∈ R, L p ν ^ (if act p then 1 else 0)) *
            (∏ p ∈ R, Λ p (1 + (n : ℂ) * (ν p.1 - ν p.2))) * M w ν) * ht w ν := by ring
      _ = _ := by rw [key]
  -- the good set
  have hgoodS := dense_good n hn ν₀ Λ hΛmero hΛne S hSR
  have hgoodSo := isOpen_good n ν₀ Λ S
  have hgood := dense_good n hn ν₀ Λ hΛmero hΛne ∅ (Finset.empty_subset _)
  have hgoodo := isOpen_good n ν₀ Λ ∅
  -- vanishing at generic points of the divisor of an active root
  have hB' : ∀ p ∈ R, act p → ∀ ν' ∈ W, ν' p.1 - ν' p.2 = ν₀ p.1 - ν₀ p.2 →
      (∀ q ∈ R, e1 q ν' ≠ 0) → F ν' = 0 := by
    intro p hpR hp ν' hν'W hH hν'e
    obtain ⟨V, hVd⟩ : ∃ V : Set (Fin r → ℂ), V = {ν | ν ∈ W ∧ ∀ q ∈ R, e1 q ν ≠ 0} :=
      ⟨_, rfl⟩
    have hν'V : ν' ∈ V := by rw [hVd]; exact ⟨hν'W, hν'e⟩
    have hVo : IsOpen V := by
      rw [hVd, isOpen_iff_mem_nhds]
      rintro ν ⟨hνW, hνe⟩
      have h1 : ∀ᶠ x in 𝓝 ν, x ∈ W := hW.mem_nhds hνW
      have h2 : ∀ᶠ x in 𝓝 ν, ∀ q ∈ R, e1 q x ≠ 0 := by
        rw [Filter.eventually_all_finset]
        intro q hq
        exact (he1an q hq ν hνW).continuousAt.eventually_ne (hνe q hq)
      exact h1.and h2
    have hVW : V ⊆ W := by rw [hVd]; exact fun ν hν => hν.1
    -- the holomorphic extension of each term
    obtain ⟨ext, hextd⟩ : ∃ ext : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ,
        ext = fun w ν => (∏ q ∈ N w, e0 q ν) / (∏ q ∈ N w, e1 q ν) * hw w ν := ⟨_, rfl⟩
    have hextan : ∀ w, ∀ ν ∈ V, AnalyticAt ℂ (ext w) ν := by
      intro w ν hν
      have hνW := hVW hν
      have hνe : ∀ q ∈ R, e1 q ν ≠ 0 := by rw [hVd] at hν; exact hν.2
      rw [hextd]
      exact ((Finset.analyticAt_fun_prod _ fun q hq => he0an q (hN w hq) ν hνW).div
        (Finset.analyticAt_fun_prod _ fun q hq => he1an q (hN w hq) ν hνW)
        (Finset.prod_ne_zero_iff.mpr fun q hq => hνe q (hN w hq))).mul (hhwan w ν hνW)
    have hagree : ∀ w, ∀ᶠ ν in 𝓝 ν', ν ∈ DM → M w ν = ext w ν := by
      intro w
      have hO : IsOpen (V ∩ DM) := hVo.inter hDM
      have heq : Set.EqOn (M w) (ext w) (V ∩ DM ∩ {ν : Fin r → ℂ | (∀ p ∈ posRoots r,
          AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))) ∧
          ∀ p ∈ (∅ : Finset (Fin r × Fin r)),
            (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0}) := by
        rintro ν ⟨⟨hνV, hνD⟩, han, -⟩
        have hνW := hVW hνV
        have hνe : ∀ q ∈ R, e1 q ν ≠ 0 := by rw [hVd] at hνV; exact hνV.2
        rw [hextd]
        exact eq_div_mul_of_prod (fun p => L p ν ^ (if act p then 1 else 0))
          (fun p => Λ p (1 + (n : ℂ) * (ν p.1 - ν p.2)))
          (fun p => Λ p ((n : ℂ) * (ν p.1 - ν p.2))) (fun p => e1 p ν) (fun p => e0 p ν)
          (M w ν) (hw w ν)
          (fun q hq => by
            simp only [hL, he1d]; exact he1 q (hN w hq) ν hνW (han q (hN w hq)).2)
          (fun q hq => by
            simp only [hL, he0d]; exact he0 q (hN w hq) ν hνW (han q (hN w hq)).1)
          (hGA w ν ⟨hνW, hνD⟩ fun q hq => han q (hN w hq))
          (fun q hq => hνe q (hN w hq))
      have heqO : Set.EqOn (M w) (ext w) (V ∩ DM) :=
        heq.of_subset_closure ((hM w).mono Set.inter_subset_right)
          (fun ν hν => (hextan w ν hν.1).continuousAt.continuousWithinAt)
          Set.inter_subset_left (hgood.open_subset_closure_inter hO)
      filter_upwards [hVo.mem_nhds hν'V] with ν hνV hνD
      exact heqO ⟨hνV, hνD⟩
    have hpairs : ∀ w, ht w ν' * ext w ν' +
        ht (w * Equiv.swap p.1 p.2) ν' * ext (w * Equiv.swap p.1 p.2) ν' = 0 := fun w =>
      hpair p hpR hp w ν' hν'W hH (ext w) (ext (w * Equiv.swap p.1 p.2))
        (hextan w ν' hν'V) (hextan _ ν' hν'V) (hagree w) (hagree _)
    have hterm : ∀ w, (∏ q ∈ R \ N w, e1 q ν') * (∏ q ∈ N w, e0 q ν') * hw w ν' * ht w ν' =
        (∏ q ∈ R, e1 q ν') * (ht w ν' * ext w ν') := by
      intro w
      have h := prod_sdiff_mul_prod_mul_eq (hN w) (fun q => e1 q ν') (fun q => e0 q ν')
        (hw w ν') fun q hq => hν'e q (hN w hq)
      rw [h, hextd]
      ring
    rw [hFd]
    simp only []
    rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.mul_sum,
      sum_eq_zero_of_add_mul_swap (Equiv.swap p.1 p.2) (fun w => ht w ν' * ext w ν') hpairs,
      mul_zero]
  -- vanishing on the divisors of the active roots
  have hB : ∀ q ∈ S, ∀ ν ∈ W, ν q.1 - ν q.2 = ν₀ q.1 - ν₀ q.2 → F ν = 0 := by
    intro p hpS ν₁ hν₁W hH
    have hpR : p ∈ R := hSR hpS
    have hp : act p := (Finset.mem_filter.mp hpS).2
    have hplt : p.1 < p.2 := mem_posRoots.mp hpR
    set v := divisorDirection p
    have hv : ∀ q ∈ R, q ≠ p → (n : ℂ) * (v q.1 - v q.2) ≠ 0 := fun q hq hqp =>
      divisorDirection_sub_ne_zero n hn hplt (mem_posRoots.mp hq) hqp
    have hline : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F (ν₁ + t • v) = 0 := by
      have hW' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ν₁ + t • v ∈ W := by
        have hc : Continuous (fun t : ℂ => ν₁ + t • v) := by fun_prop
        have h0 : Tendsto (fun t : ℂ => ν₁ + t • v) (𝓝 0) (𝓝 ν₁) := by
          simpa using hc.tendsto 0
        exact nhdsWithin_le_nhds (h0.eventually (hW.mem_nhds hν₁W))
      have hΛ' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ q ∈ R, q ≠ p →
          AnalyticAt ℂ (Λ q) (1 + (n : ℂ) * ((ν₁ + t • v) q.1 - (ν₁ + t • v) q.2)) ∧
            Λ q (1 + (n : ℂ) * ((ν₁ + t • v) q.1 - (ν₁ + t • v) q.2)) ≠ 0 := by
        rw [Filter.eventually_all_finset]
        intro q hq
        by_cases hqp : q = p
        · exact Filter.Eventually.of_forall fun t h => absurd hqp h
        · filter_upwards [eventually_root_line n q ν₁ v (hv q hq hqp) 1 (hΛmero q hq)
            (hΛne q hq)] with t ht _
          exact ht
      have hL' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ q ∈ R, q ≠ p →
          (n : ℂ) * (((ν₁ + t • v) q.1 - (ν₁ + t • v) q.2) - (ν₀ q.1 - ν₀ q.2)) ≠ 0 := by
        rw [Filter.eventually_all_finset]
        intro q hq
        by_cases hqp : q = p
        · exact Filter.Eventually.of_forall fun t h => absurd hqp h
        · filter_upwards [eventually_rootForm_ne_zero n q ν₀ ν₁ v (hv q hq hqp)] with t ht _
          exact ht
      filter_upwards [hW', hΛ', hL'] with t htW htΛ htL
      have hHt : (ν₁ + t • v) p.1 - (ν₁ + t • v) p.2 = ν₀ p.1 - ν₀ p.2 := by
        have h0 := divisorDirection_sub_self p hplt
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hH]
        linear_combination t * h0
      refine hB' p hpR hp _ htW hHt fun q hq => ?_
      by_cases hqp : q = p
      · subst hqp
        rw [he1d]
        simp only []
        rw [hHt]
        exact hact q hpR hp
      · have h := he1 q hq _ htW (htΛ q hq hqp).1
        rw [he1d]
        simp only []
        rw [← h]
        refine mul_ne_zero (pow_ne_zero _ (htL q hq hqp)) (htΛ q hq hqp).2
    exact eq_zero_of_eventually_line (hFan ν₁ hν₁W).continuousAt hline
  -- division by the root forms of the active roots
  obtain ⟨h, hh, hdiv⟩ := exists_differentiableOn_prod_mul_eq_of_vanishes_on_roots n hn S
    (fun q hq => mem_posRoots.mp (hSR hq)) ν₀ hW
    (fun ν hν => (hFan ν hν).differentiableAt.differentiableWithinAt) hB
  refine ⟨h, hh, fun ν hν hanν => ?_⟩
  -- comparison on a dense open set
  obtain ⟨O, hOd⟩ : ∃ O : Set (Fin r → ℂ), O = W ∩ U ∩
      {ν : Fin r → ℂ | ∀ p ∈ R, AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))} :=
    ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hOd]
    refine (hW.inter hU).inter ?_
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    have : ∀ᶠ x' in 𝓝 x, ∀ p ∈ R,
        AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (x' p.1 - x' p.2)) := by
      rw [Filter.eventually_all_finset]
      intro p hp
      exact (analyticAt_root n p 1 x).continuousAt.tendsto.eventually
        (hx p hp).eventually_analyticAt
    exact this
  have hνO : ν ∈ O := by rw [hOd]; exact ⟨hν, hanν⟩
  have hPan : ∀ x ∈ O, AnalyticAt ℂ
      (fun x : Fin r → ℂ => ∏ p ∈ R, Λ p (1 + (n : ℂ) * (x p.1 - x p.2))) x := by
    intro x hx
    rw [hOd] at hx
    exact Finset.analyticAt_fun_prod _ fun p hp =>
      AnalyticAt.comp (g := Λ p) (f := fun x : Fin r → ℂ => 1 + (n : ℂ) * (x p.1 - x p.2))
        (hx.2 p hp) (analyticAt_root n p 1 x)
  have hOU : O ⊆ U := by rw [hOd]; exact fun x hx => hx.1.2
  have hOW : O ⊆ W := by rw [hOd]; exact fun x hx => hx.1.1
  have heq : Set.EqOn
      (fun x => (∏ p ∈ R, Λ p (1 + (n : ℂ) * (x p.1 - x p.2))) * CT x) h
      (O ∩ (DM ∩ {ν : Fin r → ℂ | (∀ p ∈ posRoots r,
        AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))) ∧
        ∀ p ∈ S, (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0})) := by
    rintro x ⟨hxO, hxD, hxan, hxS⟩
    have h1 := hA x ⟨⟨hOW hxO, hOU hxO⟩, hxD⟩ hxan
    have h2 := hdiv x (hOW hxO)
    have hne : ∏ p ∈ S, L p x ≠ 0 := by
      rw [hL]
      exact Finset.prod_ne_zero_iff.mpr hxS
    have h3 : (∏ p ∈ S, L p x) * ((∏ p ∈ R, Λ p (1 + (n : ℂ) * (x p.1 - x p.2))) * CT x) =
        (∏ p ∈ S, L p x) * h x := by
      rw [h1, ← h2, hL]
    exact mul_left_cancel₀ hne h3
  have hdense : Dense (DM ∩ {ν : Fin r → ℂ | (∀ p ∈ posRoots r,
        AnalyticAt ℂ (Λ p) ((n : ℂ) * (ν p.1 - ν p.2)) ∧
          AnalyticAt ℂ (Λ p) (1 + (n : ℂ) * (ν p.1 - ν p.2))) ∧
        ∀ p ∈ S, (n : ℂ) * ((ν p.1 - ν p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0}) :=
    hDMd.inter_of_isOpen_left hgoodS hDM
  have heqO := heq.of_subset_closure
    (fun x hx => ((hPan x hx).continuousAt.continuousWithinAt).mul
      ((hCT x (hOU hx)).mono hOU))
    (hh.continuousOn.mono hOW) Set.inter_subset_left (hdense.open_subset_closure_inter hOo)
  exact heqO hνO

end Langlands.KazhdanPatterson.NormalizedConstantTerm
