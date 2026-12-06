import Langlands.Analysis.PolynomialExponentialArithmetic
import Langlands.Analysis.PolynomialExponentialConeDecay

/-! # Exponential decay of a polynomial exponential remainder on a cone

Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series* (2011),
end of §7: the remainder `J(T) - M(T)` of the asymptotic formula decays exponentially on the
cone of truncation parameters, uniformly in the family. This module isolates the analytic part
of that argument on a real vector space `V`.

* `IsPolyExpWithin.add`, `IsPolyExpWithin.sum`, `isPolyExpWithin_const_mul_exp`: closure
  properties of `PE_{≤ l}(A)`.
* `exists_cone_decay_of_polyExp_remainder`: if `J = M + R` beyond a translate of a chamber
  `{T : c < α(T), α ∈ Δ}`, with `M` a polynomial exponential with purely imaginary exponents,
  `R` a polynomial exponential whose exponents have real parts in a finite set of nonzero
  nonpositive combinations of the walls `α ∈ Δ`, and `J` bounded on compact sets of
  sufficiently regular points of a cone whose generators are positive on every wall, then
  `J - M` decays exponentially on the cone, uniformly in the family. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The zero function lies in `PE_{≤ 0}(A)`. -/
theorem isPolyExpWithin_zero (A : Set (V →ₗ[ℝ] ℂ)) : IsPolyExpWithin A 0 (fun _ => 0) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp,
    fun v => by simp⟩

/-- `PE_{≤ l}(A)` grows with `l`. -/
theorem IsPolyExpWithin.mono {A : Set (V →ₗ[ℝ] ℂ)} {l l' : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin A l f) (hl : l ≤ l') : IsPolyExpWithin A l' f := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfe⟩ := hf
  exact ⟨m, lam, d, P, hlam, hP, hd.trans hl, hfe⟩

/-- A finite sum of functions in `PE_{≤ l_k}(A)` lies in `PE_{≤ ∑ l_k}(A)`. -/
theorem IsPolyExpWithin.sum {A : Set (V →ₗ[ℝ] ℂ)} {κ : Type*} (s : Finset κ) (l : κ → ℕ)
    (f : κ → V → ℂ) (hf : ∀ k ∈ s, IsPolyExpWithin A (l k) (f k)) :
    IsPolyExpWithin A (∑ k ∈ s, l k) (fun v => ∑ k ∈ s, f k v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyExpWithin_zero A
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- Constant functions are polynomial functions of degree `0`. -/
theorem const_mem_polynomialFunctions (a : ℂ) :
    (fun _ : V => a) ∈ Langlands.Global.polynomialFunctions V 0 := by
  have h1 : (fun _ : V => (1 : ℂ)) ∈ Langlands.Global.polynomialFunctions V 0 :=
    Submodule.subset_span ⟨0, le_rfl, Fin.elim0, by funext v; simp⟩
  have := Submodule.smul_mem _ a h1
  convert this using 1
  funext v
  simp

/-- `v ↦ a e^{λ(v)}` lies in `PE_{≤ 1}(A)` when `λ ∈ A`. -/
theorem isPolyExpWithin_const_mul_exp {A : Set (V →ₗ[ℝ] ℂ)} {lam : V →ₗ[ℝ] ℂ} (hlam : lam ∈ A)
    (a : ℂ) : IsPolyExpWithin A 1 (fun v => a * Complex.exp (lam v)) :=
  ⟨1, fun _ => lam, fun _ => 0, fun _ => fun _ => a, fun _ => hlam,
    fun _ => const_mem_polynomialFunctions a, by simp, fun v => by simp⟩

/-- `v ↦ a e^{λ(v)} b / d` lies in `PE_{≤ 1}(A)` when `λ ∈ A`. -/
theorem isPolyExpWithin_mul_exp_mul_div {A : Set (V →ₗ[ℝ] ℂ)} {lam : V →ₗ[ℝ] ℂ}
    (hlam : lam ∈ A) (a b d : ℂ) :
    IsPolyExpWithin A 1 (fun v => a * Complex.exp (lam v) * b / d) := by
  convert isPolyExpWithin_const_mul_exp hlam (a * b / d) using 1
  funext v
  ring

/-- A finite family of positive reals has a positive lower bound. -/
theorem exists_pos_le_of_forall_pos {κ : Type*} (s : Finset κ) (f : κ → ℝ)
    (hf : ∀ k ∈ s, 0 < f k) : ∃ m : ℝ, 0 < m ∧ ∀ k ∈ s, m ≤ f k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, hm, hle⟩ := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    refine ⟨min m (f a), lt_min hm (hf a (Finset.mem_insert_self a s)), fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle k hk)

/-- A nonzero combination `∑_{α ∈ Δ} y_α α` with all `y_α ≤ 0` is negative on every vector at
which every `α ∈ Δ` is positive. -/
theorem neg_of_nonpos_combination {ι : Type*} (Δ : Finset ι) (ev : ι → V →ₗ[ℝ] ℝ)
    {w : V} (hw : ∀ α ∈ Δ, 0 < ev α w) {a : V →ₗ[ℝ] ℝ} (ha : a ≠ 0) (y : ι → ℝ)
    (hy : ∀ α, y α ≤ 0) (hay : a = ∑ α ∈ Δ, y α • ev α) : a w < 0 := by
  have hval : a w = ∑ α ∈ Δ, y α * ev α w := by
    rw [hay, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
  have hterm : ∀ α ∈ Δ, y α * ev α w ≤ 0 := fun α hα => by
    nlinarith [hy α, (hw α hα).le]
  rw [hval]
  refine lt_of_le_of_ne (Finset.sum_nonpos hterm) fun h0 => ha ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp h0
  rw [hay]
  refine Finset.sum_eq_zero fun α hα => ?_
  have : y α = 0 := by
    rcases mul_eq_zero.mp (hz α hα) with h | h
    · exact h
    · exact absurd h (hw α hα).ne'
  rw [this, zero_smul]

/-- **Lapid 2011, end of §7 (p.325): exponential decay of the remainder on the cone.**

Let `Δ` be a finite set of linear forms `ev α` on `V` (the walls), let the generators `gen j` of
a cone be positive on every wall, and consider families `J_x`, `M_x` of functions on `V`, indexed
by the `x` with `good x`. Suppose that

* every `M_x` lies in `PE_{≤ l₀}(A₀)`, where `A₀` is the set of exponents with real part `0`;
* there are a finite set `A` of nonzero combinations `∑_{α ∈ Δ} y_α α` with all `y_α ≤ 0`, an
  integer `l` and a constant `c` such that, for every `x`, `J_x - M_x` agrees on
  `{T : c < α(T), α ∈ Δ}` with some `R_x ∈ PE_{≤ l}(A₁)`, where `A₁` is the set of exponents
  whose real part lies in `A`;
* there is `c₀` such that the `J_x` are uniformly bounded on every compact set of cone
  coordinates `y` whose points `∑ⱼ yⱼ genⱼ` satisfy `c₀ < α(∑ⱼ yⱼ genⱼ)` for all `α ∈ Δ`.

Then for every `c'` there are `δ > 0`, `B` and `t₀` such that for all `τ ≥ 0` with
`∑ⱼ τⱼ ≥ t₀` the point `∑ⱼ τⱼ genⱼ` satisfies `c' < α(∑ⱼ τⱼ genⱼ)` for all `α ∈ Δ`, and
`‖J_x(∑ⱼ τⱼ genⱼ) - M_x(∑ⱼ τⱼ genⱼ)‖ ≤ B e^{-δ ∑ⱼ τⱼ}` for every `x`. -/
theorem exists_cone_decay_of_polyExp_remainder {ι : Type*} (Δ : Finset ι)
    (ev : ι → V →ₗ[ℝ] ℝ) {r : ℕ} (gen : Fin r → V) (hgen : ∀ j, ∀ α ∈ Δ, 0 < ev α (gen j))
    {X : Type*} (good : X → Prop) (Jf Mf : X → V → ℂ) (l₀ : ℕ)
    (hM : ∀ x, good x → IsPolyExpWithin {lam | ∀ v, (lam v).re = 0} l₀ (Mf x))
    (A : Finset (V →ₗ[ℝ] ℝ))
    (hA : ∀ a ∈ A, a ≠ 0 ∧ ∃ y : ι → ℝ, (∀ α, y α ≤ 0) ∧ a = ∑ α ∈ Δ, y α • ev α)
    (l : ℕ) (c : ℝ)
    (hR : ∀ x, good x → ∃ R : V → ℂ,
      IsPolyExpWithin {lam | ∃ a ∈ A, ∀ v, (lam v).re = a v} l R ∧
      ∀ T, (∀ α ∈ Δ, c < ev α T) → Jf x T - Mf x T = R T)
    (c₀ : ℝ)
    (hJ : ∀ U : Set (Fin r → ℝ), IsCompact U →
      (∀ y ∈ U, ∀ α ∈ Δ, c₀ < ev α (∑ j, y j • gen j)) →
      ∃ B : ℝ, ∀ y ∈ U, ∀ x, good x → ‖Jf x (∑ j, y j • gen j)‖ ≤ B)
    (c' : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B t₀ : ℝ, ∀ τ : Fin r → ℝ, (∀ j, 0 ≤ τ j) → t₀ ≤ ∑ j, τ j →
      (∀ α ∈ Δ, c' < ev α (∑ j, τ j • gen j)) ∧
      ∀ x, good x →
        ‖Jf x (∑ j, τ j • gen j) - Mf x (∑ j, τ j • gen j)‖ ≤
          B * Real.exp (-(δ * ∑ j, τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos r with hr | hr
  · -- no generators: the cone is `{0}` and the condition `t₀ ≤ ∑ τ` fails for `t₀ = 1`
    subst hr
    refine ⟨1, one_pos, 0, 1, fun τ _ hτ => ?_⟩
    simp at hτ
    linarith
  set j₀ : Fin r := ⟨0, hr⟩
  -- a positive lower bound for the walls on the generators
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_of_forall_pos (Δ ×ˢ (Finset.univ : Finset (Fin r)))
    (fun p => ev p.1 (gen p.2)) fun p hp => hgen p.2 p.1 (Finset.mem_product.mp hp).1
  -- a uniform decay rate of the exponents in `A` along the generators
  obtain ⟨γ, hγ0, hγ⟩ := exists_pos_le_of_forall_pos (A ×ˢ (Finset.univ : Finset (Fin r)))
    (fun p => -(p.1 (gen p.2))) fun p hp => by
      obtain ⟨hne, y, hy, hay⟩ := hA p.1 (Finset.mem_product.mp hp).1
      have := neg_of_nonpos_combination Δ ev (fun α hα => hgen p.2 α hα) hne y hy hay
      linarith
  set K₀ : ℝ := |c| + |c₀| + |c'| with hK₀
  set a : ℝ := (K₀ + 1) / m with ha
  have ha0 : 0 ≤ a := div_nonneg (by positivity) hm0.le
  have ham : a * m = K₀ + 1 := div_mul_cancel₀ _ hm0.ne'
  have hc : c < K₀ + 1 := by
    have := le_abs_self c; have := abs_nonneg c₀; have := abs_nonneg c'; linarith
  have hc₀ : c₀ < K₀ + 1 := by
    have := le_abs_self c₀; have := abs_nonneg c; have := abs_nonneg c'; linarith
  have hc' : c' < K₀ + 1 := by
    have := le_abs_self c'; have := abs_nonneg c; have := abs_nonneg c₀; linarith
  -- points with a coordinate at least `a` are regular
  have hreg : ∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i) → ∀ j, a ≤ s j →
      ∀ α ∈ Δ, K₀ + 1 ≤ ev α (∑ i, s i • gen i) := by
    intro s hs j hj α hα
    have hmj : m ≤ ev α (gen j) := hm (α, j) (Finset.mem_product.mpr ⟨hα, Finset.mem_univ j⟩)
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    calc K₀ + 1 = a * m := ham.symm
      _ ≤ s j * ev α (gen j) := mul_le_mul hj hmj hm0.le (hs j)
      _ ≤ ∑ i, s i * ev α (gen i) :=
        Finset.single_le_sum (f := fun i => s i * ev α (gen i))
          (fun i _ => mul_nonneg (hs i) (hgen i α hα).le) (Finset.mem_univ j)
  -- the union of the boxes `a e_j + [0, L]^r`
  set L : ℝ := ((l₀ : ℝ) + l) * 1 with hL
  have hL0 : 0 ≤ L := by positivity
  set lo : Fin r → Fin r → ℝ := fun j i => if i = j then a else 0 with hlo
  set hi : Fin r → Fin r → ℝ := fun j i => if i = j then a + L else L with hhi
  set U : Set (Fin r → ℝ) := ⋃ j, Set.univ.pi fun i => Set.Icc (lo j i) (hi j i) with hU
  have hUc : IsCompact U :=
    isCompact_iUnion fun j => isCompact_univ_pi fun i => isCompact_Icc
  have hUmem : ∀ y ∈ U, (∀ i, 0 ≤ y i) ∧ ∃ j, a ≤ y j := by
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    rw [Set.mem_univ_pi] at hj
    refine ⟨fun i => ?_, j, ?_⟩
    · have := (hj i).1
      by_cases hij : i = j
      · subst hij; simp [hlo] at this; linarith
      · simpa [hlo, hij] using this
    · simpa [hlo] using (hj j).1
  obtain ⟨B₀, hB₀⟩ := hJ U hUc fun y hy α hα => by
    obtain ⟨hy0, j, hj⟩ := hUmem y hy
    exact lt_of_lt_of_le hc₀ (hreg y hy0 j hj α hα)
  -- the splitting lemma along the cone
  obtain ⟨K, hK0, hK⟩ := exists_polyExp_split_cone_bound {lam : V →ₗ[ℝ] ℂ | ∀ v, (lam v).re = 0}
    {lam | ∃ a ∈ A, ∀ v, (lam v).re = a v} gen j₀ hγ0 (fun lam hlam => hlam _)
    (fun lam hlam j => by
      obtain ⟨b, hb, hbre⟩ := hlam
      rw [hbre]
      have := hγ (b, j) (Finset.mem_product.mpr ⟨hb, Finset.mem_univ j⟩)
      simp only at this
      linarith) l₀ l one_pos
  refine ⟨γ / 2, half_pos hγ0, K * B₀ * Real.exp (γ / 2 * a), r * a, ?_⟩
  intro τ hτ0 hτt
  -- some coordinate of `τ` is at least `a`
  obtain ⟨j, hj⟩ : ∃ j, a ≤ τ j := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hlt : ∑ i, τ i < ∑ _i : Fin r, a :=
      Finset.sum_lt_sum_of_nonempty ⟨j₀, Finset.mem_univ _⟩ fun i _ => hcon i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith
  refine ⟨fun α hα => lt_of_lt_of_le hc' (hreg τ hτ0 j hj α hα), fun x hx => ?_⟩
  obtain ⟨R, hRpe, hReq⟩ := hR x hx
  set τ' : Fin r → ℝ := Function.update τ j (τ j - a) with hτ'
  have hτ'0 : ∀ i, 0 ≤ τ' i := fun i => by
    by_cases hij : i = j
    · subst hij; simp only [hτ', Function.update_self]; linarith
    · simp only [hτ', Function.update_of_ne hij]; exact hτ0 i
  have hpt : ∑ i, τ i • gen i = a • gen j + ∑ i, τ' i • gen i := by
    rw [hτ', sum_update_smul]
    simp only [sub_sub_cancel_left, neg_smul]
    abel
  have hsum : ∑ i, τ' i = ∑ i, τ i - a := by
    have := sum_update_smul (V := ℝ) τ (fun _ => (1 : ℝ)) j (τ j - a)
    simp only [smul_eq_mul, mul_one] at this
    rw [hτ', this]
    ring
  -- the box bound for `M_x + R_x`
  have hbox : ∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ (l₀ + l) * 1) →
      ‖Mf x (a • gen j + ∑ i, s i • gen i) + R (a • gen j + ∑ i, s i • gen i)‖ ≤ B₀ := by
    intro s hs
    set y : Fin r → ℝ := Function.update s j (s j + a) with hy
    have hyp : a • gen j + ∑ i, s i • gen i = ∑ i, y i • gen i := by
      rw [hy, sum_update_smul]
      simp only [add_sub_cancel_left]
      abel
    have hy0 : ∀ i, 0 ≤ y i := fun i => by
      by_cases hij : i = j
      · subst hij; simp only [hy, Function.update_self]; linarith [(hs i).1]
      · simp only [hy, Function.update_of_ne hij]; exact (hs i).1
    have hyj : a ≤ y j := by simp only [hy, Function.update_self]; linarith [(hs j).1]
    have hyU : y ∈ U := by
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_univ_pi.mpr fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [hy, hlo, hhi, Function.update_self, ite_true, Set.mem_Icc]
        constructor <;> linarith [(hs i).1, (hs i).2]
      · simp only [hy, hlo, hhi, Function.update_of_ne hij, hij, ite_false, Set.mem_Icc]
        exact hs i
    rw [hyp]
    have hregy : ∀ α ∈ Δ, c < ev α (∑ i, y i • gen i) :=
      fun α hα => lt_of_lt_of_le hc (hreg y hy0 j hyj α hα)
    have := hReq (∑ i, y i • gen i) hregy
    rw [← this, add_sub_cancel]
    exact hB₀ y hyU x hx
  have hdec := hK (Mf x) R (hM x hx) hRpe (a • gen j) B₀ hbox τ' hτ'0
  have hregτ : ∀ α ∈ Δ, c < ev α (∑ i, τ i • gen i) :=
    fun α hα => lt_of_lt_of_le hc (hreg τ hτ0 j hj α hα)
  rw [hReq _ hregτ, hpt]
  refine hdec.trans (le_of_eq ?_)
  rw [hsum, show -(γ / 2) * (∑ i, τ i - a) = γ / 2 * a + -(γ / 2 * ∑ i, τ i) by ring,
    Real.exp_add]
  ring

end Langlands.Analysis
