import Langlands.Analysis.SeveralComplex.HigherOrderSchwarz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Counting forms that vanish along holomorphic parametrizations

A `ProjectiveRatioSystem Y n` records the ratio coordinates `xᵢ / xⱼ` of a map from a type
`Y` to complex projective `n`-space. For a holomorphic parametrization `σ : ℂᵗ → Y` whose
image is already the image of a compact set, the forms of degree `k` vanishing on the image
are cut out by at most `C (k + 1) ^ t` linear conditions (a Schwarz-lemma argument in the
style of Siegel). For a parametrization `τ : ℂˢ → Y` with injective differential in one
chart, the forms of degree `s m` contain `(m + 1) ^ s` forms that are linearly independent
modulo those vanishing on the image of `τ`. If every form vanishing on the image of `σ`
vanishes on the image of `τ`, then `s ≤ t`. -/

noncomputable section

open Filter Function Metric Topology MvPolynomial

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex

/-- Ratio coordinates of a map from `Y` to complex projective `n`-space: `chart j` is the
locus where the `j`-th homogeneous coordinate `xⱼ` does not vanish, and on it
`ratio j i = xᵢ / xⱼ`. -/
structure ProjectiveRatioSystem (Y : Type*) (n : ℕ) where
  /-- The locus where the `j`-th homogeneous coordinate does not vanish. -/
  chart : Fin (n + 1) → Set Y
  /-- `ratio j i` is the ratio `xᵢ / xⱼ` on `chart j`. -/
  ratio : Fin (n + 1) → Fin (n + 1) → Y → ℂ
  exists_mem_chart (y : Y) : ∃ j, y ∈ chart j
  ratio_self (j : Fin (n + 1)) (y : Y) : y ∈ chart j → ratio j j y = 1
  ratio_mul (j l i : Fin (n + 1)) (y : Y) : y ∈ chart j → y ∈ chart l →
    ratio j l y * ratio l i y = ratio j i y
  mem_chart_of_ratio_ne_zero (j l : Fin (n + 1)) (y : Y) : y ∈ chart j → ratio j l y ≠ 0 →
    y ∈ chart l

/-- Evaluation of a homogeneous polynomial of degree `k` scales by the `k`-th power. -/
theorem eval_smul_of_isHomogeneous {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    eval (a • x) P = a ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- A polynomial in analytic functions is analytic. -/
theorem analyticAt_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    {r : ι → E → ℂ} {z : E} (hr : ∀ i, AnalyticAt ℂ (r i) z) (P : MvPolynomial ι ℂ) :
    AnalyticAt ℂ (fun w => eval (fun i => r i w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hr i)

namespace ProjectiveRatioSystem

variable {Y : Type*} {n : ℕ} (Φ : ProjectiveRatioSystem Y n)

/-- The polynomials vanishing at every point of `T`, in every chart containing the point. -/
def vanishing (T : Set Y) : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) where
  carrier := {P | ∀ y ∈ T, ∀ j, y ∈ Φ.chart j → eval (fun i => Φ.ratio j i y) P = 0}
  add_mem' {P Q} hP hQ y hy j hj := by
    simp [hP y hy j hj, hQ y hy j hj]
  zero_mem' y _ j _ := by simp
  smul_mem' c P hP y hy j hj := by
    simp [hP y hy j hj]

theorem mem_vanishing {T : Set Y} {P : MvPolynomial (Fin (n + 1)) ℂ} :
    P ∈ Φ.vanishing T ↔
      ∀ y ∈ T, ∀ j, y ∈ Φ.chart j → eval (fun i => Φ.ratio j i y) P = 0 :=
  Iff.rfl

/-- For a homogeneous polynomial, the values in two charts containing a point differ by a
power of a ratio coordinate. -/
theorem eval_ratio_eq_pow_mul {P : MvPolynomial (Fin (n + 1)) ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) {j l : Fin (n + 1)} {y : Y} (hj : y ∈ Φ.chart j)
    (hl : y ∈ Φ.chart l) :
    eval (fun i => Φ.ratio j i y) P = Φ.ratio j l y ^ k * eval (fun i => Φ.ratio l i y) P := by
  have h : (fun i => Φ.ratio j i y) = Φ.ratio j l y • fun i => Φ.ratio l i y := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Φ.ratio_mul j l i y hj hl]
  rw [h, eval_smul_of_isHomogeneous hP]

/-- Every point lies in a chart in which all its ratio coordinates have norm at most one. -/
theorem exists_chart_norm_ratio_le_one (y : Y) :
    ∃ j, y ∈ Φ.chart j ∧ ∀ i, ‖Φ.ratio j i y‖ ≤ 1 := by
  obtain ⟨j₀, hj₀⟩ := Φ.exists_mem_chart y
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => ‖Φ.ratio j₀ l y‖
  have hl1 : 1 ≤ ‖Φ.ratio j₀ l y‖ := by
    have h := hl j₀
    rwa [Φ.ratio_self j₀ y hj₀, norm_one] at h
  have hpos : 0 < ‖Φ.ratio j₀ l y‖ := lt_of_lt_of_le one_pos hl1
  have hyl := Φ.mem_chart_of_ratio_ne_zero j₀ l y hj₀ (norm_pos_iff.mp hpos)
  refine ⟨l, hyl, fun i => ?_⟩
  have h1 : ‖Φ.ratio j₀ l y‖ * ‖Φ.ratio l i y‖ ≤ ‖Φ.ratio j₀ l y‖ * 1 := by
    rw [← norm_mul, Φ.ratio_mul j₀ l i y hj₀ hyl, mul_one]
    exact hl i
  exact le_of_mul_le_mul_left h1 hpos

variable {t : ℕ}

/-- Around every point of the parameter space there is a closed ball mapped into one chart,
on which all ratio coordinates of that chart have norm at most two. -/
theorem exists_closedBall_chart (σ : (Fin t → ℂ) → Y) (hopen : ∀ j, IsOpen (σ ⁻¹' Φ.chart j))
    (hana : ∀ j i z, σ z ∈ Φ.chart j → AnalyticAt ℂ (fun w => Φ.ratio j i (σ w)) z)
    (z : Fin t → ℂ) :
    ∃ j R, 0 < R ∧ closedBall z R ⊆ σ ⁻¹' Φ.chart j ∧
      ∀ w ∈ closedBall z R, ∀ i, ‖Φ.ratio j i (σ w)‖ ≤ 2 := by
  obtain ⟨j, hj, hle⟩ := Φ.exists_chart_norm_ratio_le_one (σ z)
  have hev : ∀ᶠ w in 𝓝 z, σ w ∈ Φ.chart j ∧ ∀ i, ‖Φ.ratio j i (σ w)‖ < 2 := by
    refine Filter.Eventually.and ((hopen j).mem_nhds hj) ?_
    rw [Filter.eventually_all]
    intro i
    have hc := (hana j i z hj).continuousAt.norm
    exact hc.eventually (eventually_lt_nhds (lt_of_le_of_lt (hle i) one_lt_two))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hsub : closedBall z (ε / 2) ⊆ ball z ε := closedBall_subset_ball (half_lt_self hε)
  exact ⟨j, ε / 2, half_pos hε, fun w hw => (hball w (hsub hw)).1,
    fun w hw i => ((hball w (hsub hw)).2 i).le⟩

/-- **Upper bound.** Let `σ : ℂᵗ → Y` be holomorphic in the charts, and suppose that its
image is already the image of a compact set `K`. Then there are finitely many centres `u`
such that, for every `k`, the homogeneous forms of degree `k` in the kernel of a linear map
to `ℂ ^ (u × (Fin t → Fin (k + 1)))` vanish on the image of `σ`. -/
theorem exists_kernel_le_vanishing (σ : (Fin t → ℂ) → Y)
    (hopen : ∀ j, IsOpen (σ ⁻¹' Φ.chart j))
    (hana : ∀ j i z, σ z ∈ Φ.chart j → AnalyticAt ℂ (fun w => Φ.ratio j i (σ w)) z)
    {K : Set (Fin t → ℂ)} (hK : IsCompact K) (hper : ∀ z, ∃ z' ∈ K, σ z' = σ z) :
    ∃ u : Finset (Fin t → ℂ), ∀ k : ℕ,
      ∃ T : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] (u × (Fin t → Fin (k + 1)) → ℂ),
        ∀ P, P.IsHomogeneous k → T P = 0 → P ∈ Φ.vanishing (Set.range σ) := by
  choose jj RR hR hsub hbd using Φ.exists_closedBall_chart σ hopen hana
  obtain ⟨u, -, hcover⟩ := hK.elim_nhds_subcover (fun z => ball z (RR z / 2))
    (fun z _ => ball_mem_nhds z (half_pos (hR z)))
  refine ⟨u, fun k => ?_⟩
  set F : MvPolynomial (Fin (n + 1)) ℂ → (Fin t → ℂ) → (Fin t → ℂ) → ℂ :=
    fun P a w => eval (fun i => Φ.ratio (jj a) i (σ w)) P with hF
  have hFana : ∀ P a, ∀ w ∈ closedBall a (RR a), AnalyticAt ℂ (F P a) w :=
    fun P a w hw => analyticAt_eval (fun i => hana _ i w (hsub a hw)) P
  have hFa : ∀ P a, AnalyticAt ℂ (F P a) a :=
    fun P a => hFana P a a (mem_closedBall_self (hR a).le)
  -- the iterated derivative at a centre, as a linear function of the polynomial
  let Lm : ∀ (m : ℕ) (a : Fin t → ℂ), MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin t → ℂ) ℂ := fun m a =>
    { toFun := fun P => iteratedFDeriv ℂ m (F P a) a
      map_add' := fun P Q => by
        have h : F (P + Q) a = F P a + F Q a := by
          funext w
          simp [hF]
        rw [h, iteratedFDeriv_add_apply (hFa P a).contDiffAt (hFa Q a).contDiffAt]
      map_smul' := fun c P => by
        have h : F (c • P) a = c • F P a := by
          funext w
          simp [hF, smul_eval]
        rw [h, iteratedFDeriv_const_smul_apply (hFa P a).contDiffAt, RingHom.id_apply] }
  let T : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] (u × (Fin t → Fin (k + 1)) → ℂ) :=
    LinearMap.pi fun ad : u × (Fin t → Fin (k + 1)) =>
      (lcoeff ℂ (Finsupp.equivFunOnFinite.symm fun i => (ad.2 i : ℕ))) ∘ₗ
        (diagonalPolynomial t (∑ i, (ad.2 i : ℕ))) ∘ₗ (Lm (∑ i, (ad.2 i : ℕ)) ad.1)
  refine ⟨T, fun P hP hT => ?_⟩
  -- vanishing of the low-order diagonal derivatives at the centres
  have hvan : ∀ a : u, ∀ m ≤ k, ∀ v : Fin t → ℂ,
      iteratedFDeriv ℂ m (F P a) a (fun _ => v) = 0 := by
    intro a m hm v
    have hpoly : diagonalPolynomial t m (Lm m a P) = 0 := by
      ext d'
      rw [show (0 : MvPolynomial (Fin t) ℂ).coeff d' = 0 by simp]
      by_contra hne
      have hdeg : ∑ i, d' i = m := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact isHomogeneous_diagonalPolynomial _ hne
      have hle : ∀ i, d' i < k + 1 := fun i => by
        have : d' i ≤ ∑ i, d' i := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
      let d : Fin t → Fin (k + 1) := fun i => ⟨d' i, hle i⟩
      have hd : Finsupp.equivFunOnFinite.symm (fun i => (d i : ℕ)) = d' := by
        ext i
        simp [d]
      have hsum : ∑ i, (d i : ℕ) = m := hdeg
      have h := congrFun hT (a, d)
      have key : ∀ m', m' = m → (diagonalPolynomial t m' (Lm m' a P)).coeff d' =
          (diagonalPolynomial t m (Lm m a P)).coeff d' := by
        rintro _ rfl
        rfl
      apply hne
      rw [← key _ hsum, ← hd]
      simpa [T] using h
    have h := eval_diagonalPolynomial (Lm m a P) v
    rw [hpoly, map_zero] at h
    exact h.symm
  -- the maximum of the local functions on the half balls
  have hcont : ∀ a : u, ContinuousOn (fun w => ‖F P a w‖) (closedBall (a : Fin t → ℂ) (RR a / 2)) :=
    fun a w hw => (hFana P a w (closedBall_subset_closedBall
      (half_le_self (hR a).le) hw)).continuousAt.norm.continuousWithinAt
  choose w hw hmax using fun a : u => (isCompact_closedBall (a : Fin t → ℂ) (RR a / 2)).exists_isMaxOn
    (nonempty_closedBall.mpr (half_pos (hR a)).le) (hcont a)
  have hK' : ∀ z ∈ K, ∃ a : u, z ∈ closedBall (a : Fin t → ℂ) (RR a / 2) := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (hcover hz)
    exact ⟨⟨a, ha⟩, ball_subset_closedBall hza⟩
  have hne : Nonempty u := by
    obtain ⟨z', hz', -⟩ := hper 0
    obtain ⟨a, -⟩ := hK' z' hz'
    exact ⟨a⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a : u => ‖F P a (w a)‖
  set M := ‖F P a₀ (w a₀)‖ with hMdef
  have hMbound : ∀ a : u, ∀ x ∈ closedBall (a : Fin t → ℂ) (RR a / 2), ‖F P a x‖ ≤ M :=
    fun a x hx => (hmax a hx).trans (ha₀ a)
  have hchart_of : ∀ (a : u) (x : Fin t → ℂ), x ∈ closedBall (a : Fin t → ℂ) (RR a / 2) →
      σ x ∈ Φ.chart (jj a) := fun a x hx =>
    hsub a (closedBall_subset_closedBall (half_le_self (hR a).le) hx)
  -- comparison of a local function with the maximum, through another chart
  have htrans : ∀ a : u, ∀ x ∈ closedBall (a : Fin t → ℂ) (RR a), ‖F P a x‖ ≤ 2 ^ k * M := by
    intro a x hx
    obtain ⟨z', hz'K, hz'⟩ := hper x
    obtain ⟨b, hb⟩ := hK' z' hz'K
    have hxa : σ x ∈ Φ.chart (jj a) := hsub a hx
    have hxb : σ x ∈ Φ.chart (jj b) := hz' ▸ hchart_of b z' hb
    simp only [hF]
    rw [Φ.eval_ratio_eq_pow_mul hP hxa hxb, norm_mul, norm_pow]
    have h1 : ‖Φ.ratio (jj a) (jj b) (σ x)‖ ^ k ≤ 2 ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (hbd a x hx (jj b)) k
    have h2 : ‖eval (fun i => Φ.ratio (jj b) i (σ x)) P‖ ≤ M := by
      rw [← hz']
      exact hMbound b z' hb
    exact mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (by norm_num) k)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hhalf : ∀ a : u, ∀ x ∈ closedBall (a : Fin t → ℂ) (RR a / 2), ‖F P a x‖ ≤ M / 2 := by
    intro a x hx
    have hS := norm_le_mul_div_pow_of_iteratedFDeriv_eq_zero (F := F P a) (hR a) (hFana P a)
      (n := k + 1) (Nat.succ_ne_zero k) (fun m hm v => hvan a m (Nat.lt_succ_iff.mp hm) v)
      (M := 2 ^ k * M) (fun y hy => htrans a y (sphere_subset_closedBall hy))
      (closedBall_subset_closedBall (half_le_self (hR a).le) hx)
    have hq0 : 0 ≤ ‖x - a‖ / RR a := div_nonneg (norm_nonneg _) (hR a).le
    have hq : ‖x - a‖ / RR a ≤ 1 / 2 := by
      rw [div_le_iff₀ (hR a)]
      have := mem_closedBall.mp hx
      rw [dist_eq_norm] at this
      linarith
    calc ‖F P a x‖ ≤ 2 ^ k * M * (‖x - a‖ / RR a) ^ (k + 1) := hS
      _ ≤ 2 ^ k * M * (1 / 2) ^ (k + 1) := by gcongr
      _ = M / 2 := by
        rw [pow_succ, div_pow, one_pow]
        field_simp
  have hMz : M = 0 := by
    have := hhalf a₀ (w a₀) (hw a₀)
    rw [← hMdef] at this
    linarith
  -- conclusion
  rintro _ ⟨z, rfl⟩ j hj
  obtain ⟨z', hz'K, hz'⟩ := hper z
  obtain ⟨b, hb⟩ := hK' z' hz'K
  have hzb : σ z ∈ Φ.chart (jj b) := hz' ▸ hchart_of b z' hb
  rw [Φ.eval_ratio_eq_pow_mul hP hj hzb]
  have h0 : F P b z' = 0 := norm_le_zero_iff.mp (hMz ▸ hMbound b z' hb)
  simp only [hF, hz'] at h0
  rw [h0, mul_zero]

/-- **Lower bound.** Let `τ : ℂˢ → Y` map a neighbourhood of `z₀` into the chart `j₀`, with
ratio coordinates analytic at `z₀` and jointly injective differential there. Then for every
`m` there are `(m + 1) ^ s` homogeneous forms of degree `s m` that are linearly independent
modulo the forms vanishing on the image of `τ`. -/
theorem exists_linearIndependent_mod_vanishing {s : ℕ} (τ : (Fin s → ℂ) → Y)
    (z₀ : Fin s → ℂ) (j₀ : Fin (n + 1)) (hchart : ∀ᶠ w in 𝓝 z₀, τ w ∈ Φ.chart j₀)
    (hana : ∀ i, AnalyticAt ℂ (fun w => Φ.ratio j₀ i (τ w)) z₀)
    (hinj : ∀ v, (∀ i, fderiv ℂ (fun w => Φ.ratio j₀ i (τ w)) z₀ v = 0) → v = 0) (m : ℕ) :
    ∃ f : (Fin s → Fin (m + 1)) → MvPolynomial (Fin (n + 1)) ℂ,
      (∀ d, (f d).IsHomogeneous (s * m)) ∧
      ∀ c : (Fin s → Fin (m + 1)) → ℂ, ∑ d, c d • f d ∈ Φ.vanishing (Set.range τ) → c = 0 := by
  classical
  set ρ : (Fin s → ℂ) → Fin (n + 1) → ℂ := fun w i => Φ.ratio j₀ i (τ w) with hρ
  set D : (Fin s → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    ContinuousLinearMap.pi fun i => fderiv ℂ (fun w => Φ.ratio j₀ i (τ w)) z₀ with hD
  have hρD : HasStrictFDerivAt ρ D z₀ :=
    hasStrictFDerivAt_pi.mpr fun i => (hana i).hasStrictFDerivAt
  have hDinj : LinearMap.ker (D : (Fin s → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact hinj v fun i => congrFun hv i
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hDinj
  set Lc : (Fin (n + 1) → ℂ) →L[ℂ] (Fin s → ℂ) := LinearMap.toContinuousLinearMap L with hLc
  set G : (Fin s → ℂ) → Fin s → ℂ := fun w => Lc (ρ w) with hG
  have hGD : HasStrictFDerivAt G
      ((ContinuousLinearEquiv.refl ℂ (Fin s → ℂ) : (Fin s → ℂ) ≃L[ℂ] (Fin s → ℂ)) :
        (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) z₀ := by
    have h := Lc.hasStrictFDerivAt.comp z₀ hρD
    convert h using 1
    ext v l
    have := congrArg (fun φ : (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ) => φ v l) hL
    simpa [hLc] using this.symm
  have hmap := hGD.map_nhds_eq_of_equiv
  -- linear forms realizing the coordinates of the left inverse
  set lam : Fin s → MvPolynomial (Fin (n + 1)) ℂ := fun l =>
    ∑ i, C (L (fun j => if i = j then 1 else 0) l) * X i with hlam
  have hlam_eval : ∀ (x : Fin (n + 1) → ℂ) l, eval x (lam l) = L x l := by
    intro x l
    rw [LinearMap.pi_apply_eq_sum_univ L x]
    simp [hlam, Finset.sum_apply, mul_comm]
  have hlam_hom : ∀ l, (lam l).IsHomogeneous 1 := fun l =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  set f : (Fin s → Fin (m + 1)) → MvPolynomial (Fin (n + 1)) ℂ := fun d =>
    (∏ l, lam l ^ (d l : ℕ)) * X j₀ ^ (s * m - ∑ l, (d l : ℕ)) with hf
  have hsum_le : ∀ d : Fin s → Fin (m + 1), ∑ l, (d l : ℕ) ≤ s * m := by
    intro d
    calc ∑ l, (d l : ℕ) ≤ ∑ _l : Fin s, m :=
          Finset.sum_le_sum fun l _ => Nat.lt_succ_iff.mp (d l).2
      _ = s * m := by simp
  refine ⟨f, fun d => ?_, fun c hc => ?_⟩
  · have h1 : (∏ l, lam l ^ (d l : ℕ)).IsHomogeneous (∑ l, 1 * (d l : ℕ)) :=
      IsHomogeneous.prod _ _ _ fun l _ => (hlam_hom l).pow _
    have h2 := h1.mul (isHomogeneous_X_pow (R := ℂ) j₀ (s * m - ∑ l, (d l : ℕ)))
    simp only [one_mul] at h2
    convert h2 using 1
    have := hsum_le d
    omega
  · -- the corresponding polynomial in the coordinates of `ℂˢ`
    set Q : MvPolynomial (Fin s) ℂ :=
      ∑ d, monomial (Finsupp.equivFunOnFinite.symm fun l => (d l : ℕ)) (c d) with hQ
    have hQeval : ∀ y : Fin s → ℂ, eval y Q = ∑ d, c d * ∏ l, y l ^ (d l : ℕ) := by
      intro y
      simp only [hQ, map_sum, eval_monomial]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp
    have hfeval : ∀ w, τ w ∈ Φ.chart j₀ → ∀ d,
        eval (fun i => Φ.ratio j₀ i (τ w)) (f d) = ∏ l, G w l ^ (d l : ℕ) := by
      intro w hw d
      simp [hf, hlam_eval, Φ.ratio_self j₀ (τ w) hw, hG, hLc, hρ]
    have hev : ∀ᶠ w in 𝓝 z₀, eval (G w) Q = 0 := by
      filter_upwards [hchart] with w hw
      have h := hc (τ w) ⟨w, rfl⟩ j₀ hw
      rw [map_sum] at h
      rw [hQeval, ← h]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [smul_eval, hfeval w hw d]
    have hev' : ∀ᶠ y in 𝓝 (G z₀), eval y Q = 0 := by
      rw [← hmap]
      exact hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev'
    have hQ0 : Q = 0 := by
      refine MvPolynomial.funext_set (fun l => ball (G z₀ l) ε)
        (fun l => infinite_of_mem_nhds (G z₀ l) (ball_mem_nhds _ hε)) fun y hy => ?_
      rw [map_zero]
      apply hball
      rw [ball_pi _ hε]
      exact hy
    funext d
    have h := congrArg (fun p : MvPolynomial (Fin s) ℂ =>
      p.coeff (Finsupp.equivFunOnFinite.symm fun l => (d l : ℕ))) hQ0
    rw [hQ, coeff_sum, Finset.sum_eq_single d] at h
    · simpa using h
    · intro d' _ hd'
      rw [coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      apply hd'
      funext l
      apply Fin.ext
      have := DFunLike.congr_fun heq l
      simpa using this
    · simp

/-- **Dimension comparison.** Let `σ : ℂᵗ → Y` be as in the upper bound and `τ : ℂˢ → Y` as
in the lower bound. If every homogeneous form vanishing on the image of `σ` vanishes on the
image of `τ`, then `s ≤ t`. -/
theorem le_of_vanishing_le {t s : ℕ} (σ : (Fin t → ℂ) → Y)
    (hopen : ∀ j, IsOpen (σ ⁻¹' Φ.chart j))
    (hana : ∀ j i z, σ z ∈ Φ.chart j → AnalyticAt ℂ (fun w => Φ.ratio j i (σ w)) z)
    {K : Set (Fin t → ℂ)} (hK : IsCompact K) (hper : ∀ z, ∃ z' ∈ K, σ z' = σ z)
    (τ : (Fin s → ℂ) → Y) (z₀ : Fin s → ℂ) (j₀ : Fin (n + 1))
    (hchart : ∀ᶠ w in 𝓝 z₀, τ w ∈ Φ.chart j₀)
    (hanaτ : ∀ i, AnalyticAt ℂ (fun w => Φ.ratio j₀ i (τ w)) z₀)
    (hinj : ∀ v, (∀ i, fderiv ℂ (fun w => Φ.ratio j₀ i (τ w)) z₀ v = 0) → v = 0)
    (hle : ∀ (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous k →
      P ∈ Φ.vanishing (Set.range σ) → P ∈ Φ.vanishing (Set.range τ)) :
    s ≤ t := by
  obtain ⟨u, hu⟩ := Φ.exists_kernel_le_vanishing σ hopen hana hK hper
  by_contra hlt
  push Not at hlt
  set m := u.card * s ^ t with hm
  obtain ⟨f, hfhom, hfind⟩ :=
    Φ.exists_linearIndependent_mod_vanishing τ z₀ j₀ hchart hanaτ hinj m
  obtain ⟨T, hT⟩ := hu (s * m)
  have hli : LinearIndependent ℂ fun d => T (f d) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : T (∑ d, c d • f d) = 0 := by simpa [map_sum, map_smul] using hc
    have hhom : (∑ d, c d • f d).IsHomogeneous (s * m) := by
      rw [← mem_homogeneousSubmodule]
      exact Submodule.sum_mem _ fun d _ =>
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (hfhom d))
    exact congrFun (hfind c (hle _ _ hhom (hT _ hhom h0)))
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe] at hcard
  -- `(m + 1) ^ s ≤ card u * (s m + 1) ^ t` is impossible for `t < s`
  have hs : 1 ≤ s := by omega
  have h1 : (s * m + 1) ^ t ≤ s ^ t * (m + 1) ^ t := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) t
  have h2 : (m + 1) ^ t * (m + 1) ≤ (m + 1) ^ s := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (Nat.succ_pos m) hlt
  have h3 : (m + 1) ^ t * (m + 1) ≤ (m + 1) ^ t * m := by
    calc (m + 1) ^ t * (m + 1) ≤ (m + 1) ^ s := h2
      _ ≤ u.card * (s * m + 1) ^ t := hcard
      _ ≤ u.card * (s ^ t * (m + 1) ^ t) := Nat.mul_le_mul_left _ h1
      _ = (m + 1) ^ t * m := by rw [hm]; ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (pow_pos (Nat.succ_pos m) t)
  omega

end ProjectiveRatioSystem

end Langlands.Analysis.SeveralComplex
