import Langlands.Analysis.SeveralComplex.CartanCube.Cousin

/-! # Multiplicative splitting near the identity for a real cut of a cube

Let `𝔄` be a complex Banach algebra with `‖1‖ = 1` (for instance the algebra of continuous
linear endomorphisms of `Fin N → ℂ` with `N ≥ 1`, i.e. square matrices of positive size), and
let `σ` be a finite coordinate type. For the real cut of a cube `Q` in the coordinate `j` along
`re z_j = t`, with `(Q.lo j).re ≤ t ≤ (Q.hi j).re`, `exists_mul_split` shows: for every `δ > 0`
there is `ε > 0` such that every `g : (σ → ℂ) → 𝔄` holomorphic on `S.thick δ` with
`‖g - 1‖ ≤ ε` there factors as `g = g' * g''` on
`S.thick (δ / 2)`, with `g'` holomorphic and invertible on `X'.thick (δ / 2)` and `g''`
holomorphic and invertible on `X''.thick (δ / 2)`. Here `X' = Q.cutLeft j t`,
`X'' = Q.cutRight j t`, `S = Q.slice j t`.

This is Cartan's lemma on holomorphic matrices near the identity (H. Cartan, *Sur les matrices
holomorphes de n variables complexes*, J. Math. Pures Appl. 19 (1940); Gunning–Rossi, Ch. VI.E).
The proof iterates the additive splitting `exists_cousin_split`: on the shrinking neighbourhoods
`S.thick d_k`, `d_k = δ / 2 + δ / 2 · 2⁻ᵏ`, write `g_k - 1 = a'_k - a''_k` and put
`g_{k+1} = (1 - a'_k) g_k (1 + a''_k)`; if `‖a'_k‖, ‖a''_k‖ ≤ α ≤ 1/2`, then
`‖g_{k+1} - 1‖ ≤ 4 α²` is quadratically small
(`norm_one_sub_mul_mul_one_add_sub_one_le`), so `‖g_k - 1‖ ≤ ε 8⁻ᵏ` and `‖a'_k‖, ‖a''_k‖ ≤ 2⁻ᵏ/8`.
The products `P'_n = (1 - a'_{n-1}) ⋯ (1 - a'_0)` and `P''_n = (1 + a''_0) ⋯ (1 + a''_{n-1})`
converge uniformly (`exists_tendstoUniformlyOn_of_norm_succ_sub_le`) to holomorphic maps within
distance `1/2` of `1`, and `P'_n g P''_n = g_n → 1`; hence `g = P'⁻¹ P''⁻¹`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Set Filter Metric
open scoped Topology

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [NormOneClass 𝔄]

omit [NormedAlgebra ℂ 𝔄] [NormOneClass 𝔄] in
/-- The quadratic estimate of one splitting step: if `‖x‖ ≤ α`, `‖y‖ ≤ α` and `α ≤ 1/2`, then
`‖(1 - x)(1 + (x - y))(1 + y) - 1‖ ≤ 4 α²`. -/
theorem norm_one_sub_mul_mul_one_add_sub_one_le {x y : 𝔄} {α : ℝ} (hx : ‖x‖ ≤ α)
    (hy : ‖y‖ ≤ α) (hα : α ≤ 1 / 2) :
    ‖(1 - x) * (1 + (x - y)) * (1 + y) - 1‖ ≤ 4 * α ^ 2 := by
  have hid : (1 - x) * (1 + (x - y)) * (1 + y) - 1 =
      -(y * y) - x * x - x * x * y + x * y + x * y * y := by noncomm_ring
  rw [hid]
  have h0 : 0 ≤ α := (norm_nonneg _).trans hx
  have hyy : ‖y * y‖ ≤ α * α := norm_mul_le_of_le hy hy
  have hxx : ‖x * x‖ ≤ α * α := norm_mul_le_of_le hx hx
  have hxy : ‖x * y‖ ≤ α * α := norm_mul_le_of_le hx hy
  have hxxy : ‖x * x * y‖ ≤ α * α * α := norm_mul_le_of_le hxx hy
  have hxyy : ‖x * y * y‖ ≤ α * α * α := norm_mul_le_of_le hxy hy
  have t1 := norm_add_le (-(y * y) - x * x - x * x * y + x * y) (x * y * y)
  have t2 := norm_add_le (-(y * y) - x * x - x * x * y) (x * y)
  have t3 := norm_sub_le (-(y * y) - x * x) (x * x * y)
  have t4 := norm_sub_le (-(y * y)) (x * x)
  rw [norm_neg] at t4
  have : α * α * α ≤ α * α / 2 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

omit [NormedAlgebra ℂ 𝔄] in
/-- In a complete normed ring with `‖1‖ = 1`, a sequence `P n` of maps with `P 0 = 1` on a set
`T` whose consecutive terms satisfy `‖P (n+1) - P n‖ ≤ 2⁻ⁿ/8 ‖P n‖` on `T` converges uniformly on
`T` to a map within distance `1/2` of `1` on `T`. -/
theorem exists_tendstoUniformlyOn_of_norm_succ_sub_le [CompleteSpace 𝔄] {X : Type*} {T : Set X}
    (P : ℕ → X → 𝔄) (h0 : ∀ x ∈ T, P 0 x = 1)
    (hstep : ∀ n, ∀ x ∈ T, ‖P (n + 1) x - P n x‖ ≤ (1 / 2) ^ n / 8 * ‖P n x‖) :
    ∃ L : X → 𝔄, TendstoUniformlyOn P L atTop T ∧ ∀ x ∈ T, ‖L x - 1‖ ≤ 1 / 2 := by
  have hb : ∀ n, ∀ x ∈ T, ‖P n x - 1‖ ≤ (1 - (1 / 2) ^ n) / 2 := by
    intro n
    induction n with
    | zero => intro x hx; simp [h0 x hx]
    | succ n ih =>
      intro x hx
      have h1 := ih x hx
      have hpow : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      have hPn : ‖P n x‖ ≤ 3 / 2 := by
        calc ‖P n x‖ = ‖(P n x - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖P n x - 1‖ + ‖(1 : 𝔄)‖ := norm_add_le _ _
          _ ≤ 3 / 2 := by rw [norm_one]; linarith
      have h2 := hstep n x hx
      calc ‖P (n + 1) x - 1‖ ≤ ‖P (n + 1) x - P n x‖ + ‖P n x - 1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (1 / 2) ^ n / 8 * (3 / 2) + (1 - (1 / 2) ^ n) / 2 := by
            have : (1 / 2) ^ n / 8 * ‖P n x‖ ≤ (1 / 2) ^ n / 8 * (3 / 2) :=
              mul_le_mul_of_nonneg_left hPn (by positivity)
            linarith
        _ ≤ (1 - (1 / 2) ^ (n + 1)) / 2 := by rw [pow_succ]; nlinarith
  have hb' : ∀ n, ∀ x ∈ T, ‖P n x - 1‖ ≤ 1 / 2 := fun n x hx =>
    (hb n x hx).trans (by have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
                          linarith)
  have hdist : ∀ x ∈ T, ∀ n, dist (P n x) (P (n + 1) x) ≤ 1 / 2 / 2 / 2 ^ n := by
    intro x hx n
    rw [dist_eq_norm, norm_sub_rev]
    have hPn : ‖P n x‖ ≤ 3 / 2 := by
      calc ‖P n x‖ = ‖(P n x - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖P n x - 1‖ + ‖(1 : 𝔄)‖ := norm_add_le _ _
        _ ≤ 3 / 2 := by rw [norm_one]; linarith [hb' n x hx]
    calc ‖P (n + 1) x - P n x‖ ≤ (1 / 2) ^ n / 8 * ‖P n x‖ := hstep n x hx
      _ ≤ (1 / 2) ^ n / 8 * (3 / 2) := mul_le_mul_of_nonneg_left hPn (by positivity)
      _ ≤ 1 / 2 / 2 / 2 ^ n := by
          rw [show (1 : ℝ) / 2 / 2 / 2 ^ n = 1 / 4 * (1 / 2) ^ n by rw [one_div_pow]; ring]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hlim : ∀ x ∈ T, ∃ L, Tendsto (fun n => P n x) atTop (𝓝 L) := fun x hx =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hdist x hx))
  choose! L hL using hlim
  refine ⟨L, ?_, fun x hx => ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm]
    exact (dist_le_of_le_geometric_two_of_tendsto (hdist x hx) (hL x hx) n).trans_lt hn
  · exact le_of_tendsto' (((hL x hx).sub_const 1).norm) fun n => hb' n x hx

variable [CompleteSpace 𝔄]

omit [NormedAlgebra ℂ 𝔄] [NormOneClass 𝔄] in
theorem isUnit_of_norm_sub_one_lt {u : 𝔄} (hu : ‖u - 1‖ < 1) : IsUnit u := by
  have := IsUnit.one_sub_of_norm_lt_one (x := 1 - u) (by rwa [norm_sub_rev])
  simpa using this

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Cartan's splitting lemma** near the identity, for the real cut of a cube. -/
theorem exists_mul_split (Q : Cube σ) (j : σ) {t : ℝ} (ht : t ≤ (Q.hi j).re)
    (ht' : (Q.lo j).re ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ g : (σ → ℂ) → 𝔄, DifferentiableOn ℂ g ((Q.slice j t).thick δ) →
      (∀ z ∈ (Q.slice j t).thick δ, ‖g z - 1‖ ≤ ε) →
      ∃ g' g'' : (σ → ℂ) → 𝔄,
        DifferentiableOn ℂ g' ((Q.cutLeft j t ht ht').thick (δ / 2)) ∧
        DifferentiableOn ℂ g'' ((Q.cutRight j t ht ht').thick (δ / 2)) ∧
        (∀ z ∈ (Q.cutLeft j t ht ht').thick (δ / 2), IsUnit (g' z)) ∧
        (∀ z ∈ (Q.cutRight j t ht ht').thick (δ / 2), IsUnit (g'' z)) ∧
        ∀ z ∈ (Q.slice j t).thick (δ / 2), g z = g' z * g'' z := by
  set ℓ := (Q.hi j).im - (Q.lo j).im
  have hℓ : 0 ≤ ℓ := sub_nonneg.2 (Q.im_le j)
  set K := 4 * δ + ℓ
  have hK : 0 < K := by positivity
  have hδK : 4 * δ ≤ K := by simp only [K]; linarith
  set ε := δ ^ 2 / (512 * K ^ 2)
  refine ⟨ε, by positivity, fun g hg hg1 => ?_⟩
  set S := Q.slice j t
  set X' := Q.cutLeft j t ht ht'
  set X'' := Q.cutRight j t ht ht'
  set d : ℕ → ℝ := fun k => δ / 2 + δ / 2 * (1 / 2) ^ k
  have hd0 : d 0 = δ := by simp only [d]; ring
  have hdsucc : ∀ k, d k - d (k + 1) = δ / 4 * (1 / 2) ^ k := by
    intro k; simp only [d, pow_succ]; ring
  have hdge : ∀ k, δ / 2 < d k := fun k => by simp only [d]; have : 0 < δ / 2 * (1 / 2) ^ k := by positivity
                                              linarith
  have hdle : ∀ k, d k ≤ δ := fun k => by
    simp only [d]
    have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hdanti : ∀ k, d (k + 1) < d k := fun k => by
    have := hdsucc k; have : 0 < δ / 4 * (1 / 2) ^ k := by positivity
    linarith
  have hSX' : ∀ r, S.thick r ⊆ X'.thick r := fun r z hz => by
    rw [← Cube.thick_cutLeft_inter_thick_cutRight ht ht'] at hz; exact hz.1
  have hSX'' : ∀ r, S.thick r ⊆ X''.thick r := fun r z hz => by
    rw [← Cube.thick_cutLeft_inter_thick_cutRight ht ht'] at hz; exact hz.2
  -- the bound `α k` on the splitting terms at step `k`
  set α : ℕ → ℝ := fun k => δ / (128 * K) * (1 / 4) ^ k
  have hα_cousin : ∀ k, (4 * d k + ℓ) * (ε * (1 / 8) ^ k) / (d k - d (k + 1)) ≤ α k := by
    intro k
    rw [hdsucc]
    have h8 : ((1 : ℝ) / 8) ^ k = (1 / 4) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    have heq : (4 * d k + ℓ) * (ε * (1 / 8) ^ k) / (δ / 4 * (1 / 2) ^ k) =
        (4 * d k + ℓ) * (δ / (128 * K ^ 2)) * (1 / 4) ^ k := by
      rw [h8]; simp only [ε]; field_simp; ring
    rw [heq]
    have hK2 : K * (δ / (128 * K ^ 2)) = δ / (128 * K) := by field_simp
    calc (4 * d k + ℓ) * (δ / (128 * K ^ 2)) * (1 / 4) ^ k
        ≤ K * (δ / (128 * K ^ 2)) * (1 / 4) ^ k := by
          gcongr
          simp only [K]; linarith [hdle k]
      _ = α k := by rw [hK2]
  have hα_small : ∀ k, α k ≤ (1 / 2) ^ k / 8 := by
    intro k
    have h1 : δ / (128 * K) ≤ 1 / 512 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : ((1 : ℝ) / 4) ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h3 : (0 : ℝ) ≤ (1 / 4) ^ k := by positivity
    calc α k ≤ 1 / 512 * (1 / 2) ^ k := mul_le_mul h1 h2 h3 (by norm_num)
      _ ≤ (1 / 2) ^ k / 8 := by have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
                                linarith
  have hα_half : ∀ k, α k ≤ 1 / 2 := fun k => (hα_small k).trans (by
    have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith)
  have hα_quad : ∀ k, 4 * α k ^ 2 ≤ ε * (1 / 8) ^ (k + 1) := by
    intro k
    have h16 : ((1 : ℝ) / 4) ^ k * (1 / 4) ^ k = (1 / 16) ^ k := by rw [← mul_pow]; norm_num
    have heq : 4 * α k ^ 2 = δ ^ 2 / (4096 * K ^ 2) * (1 / 16) ^ k := by
      simp only [α]; rw [← h16]; field_simp; ring
    have heq' : ε * (1 / 8) ^ (k + 1) = δ ^ 2 / (4096 * K ^ 2) * (1 / 8) ^ k := by
      simp only [ε]; rw [pow_succ]; field_simp; ring
    rw [heq, heq']
    gcongr
    norm_num
  -- one step of the iteration
  have hstep : ∀ (k : ℕ) (h : (σ → ℂ) → 𝔄), ∃ a' a'' : (σ → ℂ) → 𝔄,
      (DifferentiableOn ℂ h (S.thick (d k)) ∧ ∀ z ∈ S.thick (d k), ‖h z - 1‖ ≤ ε * (1 / 8) ^ k) →
      DifferentiableOn ℂ a' (X'.thick (d (k + 1))) ∧
      DifferentiableOn ℂ a'' (X''.thick (d (k + 1))) ∧
      (∀ z ∈ X'.thick (d (k + 1)), ‖a' z‖ ≤ (1 / 2) ^ k / 8) ∧
      (∀ z ∈ X''.thick (d (k + 1)), ‖a'' z‖ ≤ (1 / 2) ^ k / 8) ∧
      (∀ z ∈ S.thick (d (k + 1)), ‖(1 - a' z) * h z * (1 + a'' z) - 1‖ ≤ ε * (1 / 8) ^ (k + 1)) := by
    intro k h
    by_cases hh : DifferentiableOn ℂ h (S.thick (d k)) ∧
      ∀ z ∈ S.thick (d k), ‖h z - 1‖ ≤ ε * (1 / 8) ^ k
    swap
    · exact ⟨0, 0, fun H => absurd H hh⟩
    obtain ⟨hhd, hhb⟩ := hh
    have hη : 0 < d k - d (k + 1) := by linarith [hdanti k]
    obtain ⟨a', a'', ha', ha'', heq, hb', hb''⟩ := exists_cousin_split Q j ht ht' hη
      (by linarith [hdge (k + 1)] : d k - d (k + 1) < d k) (f := fun z => h z - 1)
      (hhd.sub_const 1) hhb
    rw [sub_sub_cancel] at ha' ha'' heq hb' hb''
    have hb'α : ∀ z ∈ X'.thick (d (k + 1)), ‖a' z‖ ≤ α k := fun z hz => (hb' z hz).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simp only [ℓ]; exact le_rfl) (by positivity)) hη.le).trans (hα_cousin k))
    have hb''α : ∀ z ∈ X''.thick (d (k + 1)), ‖a'' z‖ ≤ α k := fun z hz => (hb'' z hz).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simp only [ℓ]; exact le_rfl) (by positivity)) hη.le).trans (hα_cousin k))
    refine ⟨a', a'', fun _ => ⟨ha', ha'', fun z hz => (hb'α z hz).trans (hα_small k),
      fun z hz => (hb''α z hz).trans (hα_small k), fun z hz => ?_⟩⟩
    have hgz : h z = 1 + (a' z - a'' z) := by
      have := heq z hz; rw [← this]; abel
    rw [hgz]
    exact (norm_one_sub_mul_mul_one_add_sub_one_le (hb'α z (hSX' _ hz)) (hb''α z (hSX'' _ hz))
      (hα_half k)).trans (hα_quad k)
  choose A' A'' hA using hstep
  -- the iterates `G k`
  let G : ℕ → (σ → ℂ) → 𝔄 := fun n => Nat.rec (motive := fun _ => (σ → ℂ) → 𝔄) g
    (fun k gk => fun z => (1 - A' k gk z) * gk z * (1 + A'' k gk z)) n
  have hGs : ∀ k z, G (k + 1) z = (1 - A' k (G k) z) * G k z * (1 + A'' k (G k) z) :=
    fun k z => rfl
  have hinv : ∀ k, DifferentiableOn ℂ (G k) (S.thick (d k)) ∧
      ∀ z ∈ S.thick (d k), ‖G k z - 1‖ ≤ ε * (1 / 8) ^ k := by
    intro k
    induction k with
    | zero => rw [hd0]; exact ⟨hg, fun z hz => by show ‖g z - 1‖ ≤ ε * (1 / 8) ^ 0; simpa using hg1 z hz⟩
    | succ k ih =>
      obtain ⟨ha', ha'', -, -, hq⟩ := hA k (G k) ih
      refine ⟨?_, fun z hz => by rw [hGs]; exact hq z hz⟩
      have hSk : S.thick (d (k + 1)) ⊆ S.thick (d k) := S.thick_mono (hdanti k).le
      have : DifferentiableOn ℂ (fun z => (1 - A' k (G k) z) * G k z * (1 + A'' k (G k) z))
          (S.thick (d (k + 1))) :=
        (((differentiableOn_const 1).sub (ha'.mono (hSX' _))).mul (ih.1.mono hSk)).mul
          ((differentiableOn_const 1).add (ha''.mono (hSX'' _)))
      exact this.congr fun z _ => hGs k z
  set a' : ℕ → (σ → ℂ) → 𝔄 := fun k => A' k (G k)
  set a'' : ℕ → (σ → ℂ) → 𝔄 := fun k => A'' k (G k)
  have ha := fun k => hA k (G k) (hinv k)
  -- the partial products
  let P' : ℕ → (σ → ℂ) → 𝔄 := fun n => Nat.rec (motive := fun _ => (σ → ℂ) → 𝔄) (fun _ => 1)
    (fun k p => fun z => (1 - a' k z) * p z) n
  let P'' : ℕ → (σ → ℂ) → 𝔄 := fun n => Nat.rec (motive := fun _ => (σ → ℂ) → 𝔄) (fun _ => 1)
    (fun k p => fun z => p z * (1 + a'' k z)) n
  have hP's : ∀ k z, P' (k + 1) z = (1 - a' k z) * P' k z := fun k z => rfl
  have hP''s : ∀ k z, P'' (k + 1) z = P'' k z * (1 + a'' k z) := fun k z => rfl
  have hGP : ∀ n z, G n z = P' n z * g z * P'' n z := by
    intro n
    induction n with
    | zero => intro z; show g z = 1 * g z * 1; simp
    | succ n ih =>
      intro z
      rw [hGs, hP's, hP''s, ih]
      simp only [mul_assoc]
      rfl
  have hT' : ∀ z ∈ X'.thick (δ / 2), ∀ k, z ∈ X'.thick (d (k + 1)) := fun z hz k =>
    X'.thick_mono (hdge (k + 1)).le hz
  have hT'' : ∀ z ∈ X''.thick (δ / 2), ∀ k, z ∈ X''.thick (d (k + 1)) := fun z hz k =>
    X''.thick_mono (hdge (k + 1)).le hz
  obtain ⟨L', hL', hL'1⟩ := exists_tendstoUniformlyOn_of_norm_succ_sub_le (T := X'.thick (δ / 2))
    P' (fun _ _ => rfl) (fun n z hz => by
      rw [hP's]
      calc ‖(1 - a' n z) * P' n z - P' n z‖ = ‖-(a' n z * P' n z)‖ := by congr 1; noncomm_ring
        _ ≤ ‖a' n z‖ * ‖P' n z‖ := by rw [norm_neg]; exact norm_mul_le _ _
        _ ≤ (1 / 2) ^ n / 8 * ‖P' n z‖ :=
            mul_le_mul_of_nonneg_right ((ha n).2.2.1 z (hT' z hz n)) (norm_nonneg _))
  obtain ⟨L'', hL'', hL''1⟩ := exists_tendstoUniformlyOn_of_norm_succ_sub_le
    (T := X''.thick (δ / 2)) P'' (fun _ _ => rfl) (fun n z hz => by
      rw [hP''s]
      calc ‖P'' n z * (1 + a'' n z) - P'' n z‖ = ‖P'' n z * a'' n z‖ := by congr 1; noncomm_ring
        _ ≤ ‖P'' n z‖ * ‖a'' n z‖ := norm_mul_le _ _
        _ ≤ ‖P'' n z‖ * ((1 / 2) ^ n / 8) :=
            mul_le_mul_of_nonneg_left ((ha n).2.2.2.1 z (hT'' z hz n)) (norm_nonneg _)
        _ = (1 / 2) ^ n / 8 * ‖P'' n z‖ := mul_comm _ _)
  -- holomorphy of the partial products and of the limits
  have hP'd : ∀ n, DifferentiableOn ℂ (P' n) (X'.thick (δ / 2)) := by
    intro n
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have : DifferentiableOn ℂ (fun z => (1 - a' n z) * P' n z) (X'.thick (δ / 2)) :=
        ((differentiableOn_const 1).sub ((ha n).1.mono fun z hz => hT' z hz n)).mul ih
      exact this.congr fun z _ => hP's n z
  have hP''d : ∀ n, DifferentiableOn ℂ (P'' n) (X''.thick (δ / 2)) := by
    intro n
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have : DifferentiableOn ℂ (fun z => P'' n z * (1 + a'' n z)) (X''.thick (δ / 2)) :=
        ih.mul ((differentiableOn_const 1).add ((ha n).2.1.mono fun z hz => hT'' z hz n))
      exact this.congr fun z _ => hP''s n z
  have hL'd := differentiableOn_of_tendstoUniformlyOn (X'.isOpen_thick _) hP'd hL'
  have hL''d := differentiableOn_of_tendstoUniformlyOn (X''.isOpen_thick _) hP''d hL''
  have hL'u : ∀ z ∈ X'.thick (δ / 2), IsUnit (L' z) := fun z hz =>
    isUnit_of_norm_sub_one_lt ((hL'1 z hz).trans_lt (by norm_num))
  have hL''u : ∀ z ∈ X''.thick (δ / 2), IsUnit (L'' z) := fun z hz =>
    isUnit_of_norm_sub_one_lt ((hL''1 z hz).trans_lt (by norm_num))
  refine ⟨fun z => Ring.inverse (L' z), fun z => Ring.inverse (L'' z), hL'd.inverse hL'u,
    hL''d.inverse hL''u, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨U, hU⟩ := hL'u z hz
    show IsUnit (Ring.inverse (L' z))
    rw [← hU, Ring.inverse_unit]; exact (U⁻¹).isUnit
  · obtain ⟨U, hU⟩ := hL''u z hz
    show IsUnit (Ring.inverse (L'' z))
    rw [← hU, Ring.inverse_unit]; exact (U⁻¹).isUnit
  · -- the limit identity `L' g L'' = 1`
    have hz' := hSX' _ hz
    have hz'' := hSX'' _ hz
    have hlim1 : Tendsto (fun n => G n z) atTop (𝓝 (L' z * g z * L'' z)) := by
      simp only [hGP]
      exact ((hL'.tendsto_at hz').mul tendsto_const_nhds).mul (hL''.tendsto_at hz'')
    have hlim2 : Tendsto (fun n => G n z) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h8 : Tendsto (fun n : ℕ => ε * (1 / 8 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
          (by norm_num)).const_mul ε
      exact squeeze_zero (fun n => norm_nonneg _)
        (fun n => (hinv n).2 z (S.thick_mono (hdge n).le hz)) h8
    have hone : L' z * g z * L'' z = 1 := tendsto_nhds_unique hlim1 hlim2
    obtain ⟨U, hU⟩ := hL'u z hz'
    obtain ⟨W, hW⟩ := hL''u z hz''
    simp only
    rw [← hU, ← hW, Ring.inverse_unit, Ring.inverse_unit]
    rw [← hU, ← hW] at hone
    calc g z = ↑U⁻¹ * (↑U * g z * ↑W) * ↑W⁻¹ := by simp [mul_assoc]
      _ = ↑U⁻¹ * ↑W⁻¹ := by rw [hone, mul_one]

end Langlands.Analysis.SeveralComplex.CartanCube
