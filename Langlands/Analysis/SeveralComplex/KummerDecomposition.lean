import Langlands.Analysis.SeveralComplex.HyperplaneRiemannExtension
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! # Holomorphic functions on Kummer coverings of polydiscs

Let `ι` be a finite index type and `m : ι → ℕ` have positive values. The Kummer map
`w ↦ (w i ^ m i)ᵢ` of `ι → ℂ` is a branched covering.
A holomorphic function on the preimage of an open set `Ω` is uniquely a sum
`∑ b, (∏ i, w i ^ b i) * h b (w ^ m)` over exponents `b i < m i`, with `h b` holomorphic on `Ω`.
The monomials form a basis for the holomorphic functions on the preimage over the ring of
holomorphic functions on `Ω`. -/

noncomputable section

open Set Filter Metric Topology Function

namespace Langlands.Analysis.SeveralComplex

/-- The number `exp (2πi / N)`, a primitive `N`-th root of unity when `N > 0`. -/
def unitRoot (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem isPrimitiveRoot_unitRoot {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (unitRoot N) N :=
  Complex.isPrimitiveRoot_exp N hN

theorem unitRoot_pow_self (N : ℕ) : unitRoot N ^ N = 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (isPrimitiveRoot_unitRoot hN).pow_eq_one

theorem unitRoot_ne_zero (N : ℕ) : unitRoot N ≠ 0 := Complex.exp_ne_zero _

/-- The geometric sum of an `N`-th root of unity. -/
theorem geom_sum_of_pow_eq_one {x : ℂ} {N : ℕ} (hx : x ^ N = 1) :
    ∑ b ∈ Finset.range N, x ^ b = if x = 1 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hx, sub_self, zero_div]

/-- Two powers of the primitive `N`-th root of unity with exponents below `N` agree only if the
exponents agree. -/
theorem unitRoot_pow_inj {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : unitRoot N ^ a = unitRoot N ^ b) : a = b :=
  (isPrimitiveRoot_unitRoot (by omega)).pow_inj ha hb h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Operations on one coordinate -/

/-- Multiplication of the coordinate `i` by `c`. -/
def coordMul (i : ι) (c : ℂ) (w : ι → ℂ) : ι → ℂ := update w i (c * w i)

/-- The `N`-th power of the coordinate `i`. -/
def coordPow (i : ι) (N : ℕ) (w : ι → ℂ) : ι → ℂ := update w i (w i ^ N)

theorem differentiableAt_update_comp (i : ι) {g : ℂ → ℂ} {w : ι → ℂ}
    (hg : DifferentiableAt ℂ g (w i)) :
    DifferentiableAt ℂ (fun z : ι → ℂ => update z i (g (z i))) w := by
  rw [differentiableAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact hg.comp w (differentiableAt_apply j w)
  · simp only [update_of_ne hj]
    exact differentiableAt_apply j w

omit [Fintype ι] in
theorem continuousAt_update_comp (i : ι) {g : ℂ → ℂ} {w : ι → ℂ}
    (hg : ContinuousAt g (w i)) :
    ContinuousAt (fun z : ι → ℂ => update z i (g (z i))) w := by
  rw [continuousAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact ContinuousAt.comp (f := fun z : ι → ℂ => z j) (x := w) hg
      (continuous_apply j).continuousAt
  · simp only [update_of_ne hj]
    exact (continuous_apply j).continuousAt

theorem differentiable_coordMul (i : ι) (c : ℂ) : Differentiable ℂ (coordMul i c) := fun _ =>
  differentiableAt_update_comp i (g := fun x => c * x) ((differentiableAt_id).const_mul c)

theorem differentiable_coordPow (i : ι) (N : ℕ) : Differentiable ℂ (coordPow i N) := fun _ =>
  differentiableAt_update_comp i (g := fun x => x ^ N) (differentiableAt_pow N)

theorem continuous_coordPow (i : ι) (N : ℕ) : Continuous (coordPow (ι := ι) i N) :=
  (differentiable_coordPow i N).continuous

omit [Fintype ι] in
theorem coordMul_coordMul (i : ι) (a c : ℂ) (w : ι → ℂ) :
    coordMul i a (coordMul i c w) = coordMul i (a * c) w := by
  simp only [coordMul, update_self, update_idem, mul_assoc]

omit [Fintype ι] in
theorem coordMul_one (i : ι) (w : ι → ℂ) : coordMul i 1 w = w := by
  simp [coordMul]

omit [Fintype ι] in
theorem coordPow_coordMul (i : ι) {N : ℕ} {c : ℂ} (hc : c ^ N = 1) (w : ι → ℂ) :
    coordPow i N (coordMul i c w) = coordPow i N w := by
  simp only [coordPow, coordMul, update_self, update_idem, mul_pow, hc, one_mul]

omit [Fintype ι] in
theorem coordMul_of_eq_zero (i : ι) (c : ℂ) {w : ι → ℂ} (hw : w i = 0) : coordMul i c w = w := by
  simp [coordMul, hw]

omit [DecidableEq ι] in
/-- Two continuous functions on an open set that agree off the coordinate hyperplane
`{w i = 0}` agree on the whole set. -/
theorem eqOn_of_coord_ne_zero {U : Set (ι → ℂ)} (hU : IsOpen U) (i : ι) {f g : (ι → ℂ) → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ w ∈ U, w i ≠ 0 → f w = g w) :
    EqOn f g U := by
  intro x hx
  let ℓ : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hℓ : ℓ ≠ 0 := by
    intro h0
    have := congrArg (fun L : (ι → ℂ) →L[ℂ] ℂ => L (fun _ => 1)) h0
    simp [ℓ] at this
  have hcl : x ∈ closure (U ∩ {y | ℓ y ≠ 0}) :=
    (dense_setOf_ne_zero hℓ).open_subset_closure_inter hU hx
  have : (𝓝[U ∩ {y | ℓ y ≠ 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto f (𝓝[U ∩ {y | ℓ y ≠ 0}] x) (𝓝 (f x)) :=
    (hf.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[U ∩ {y | ℓ y ≠ 0}] x) (𝓝 (g x)) :=
    (hg.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1
    (h2.congr' (eventually_nhdsWithin_of_forall fun y hy => (h y hy.1 hy.2).symm))

/-! ### Isotypic components for one coordinate -/

/-- The component of `φ` on which multiplication of the coordinate `i` by `exp (2πi/N)` acts by
`exp (2πi b/N)`. -/
def isotypic (i : ι) (N b : ℕ) (φ : (ι → ℂ) → ℂ) (w : ι → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (unitRoot N ^ (k * b))⁻¹ * φ (coordMul i (unitRoot N ^ k) w)

omit [Fintype ι] in
theorem sum_isotypic (i : ι) {N : ℕ} (hN : N ≠ 0) (φ : (ι → ℂ) → ℂ) (w : ι → ℂ) :
    ∑ b ∈ Finset.range N, isotypic i N b φ w = φ w := by
  simp only [isotypic, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Finset.range N, ∑ b ∈ Finset.range N,
      (unitRoot N ^ (k * b))⁻¹ * φ (coordMul i (unitRoot N ^ k) w) =
      if k = 0 then (N : ℂ) * φ w else 0 := by
    intro k hk
    rw [← Finset.sum_mul]
    have hx : ((unitRoot N ^ k)⁻¹) ^ N = 1 := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, unitRoot_pow_self, one_pow, inv_one]
    have hsum := geom_sum_of_pow_eq_one hx
    simp only [← inv_pow, ← pow_mul] at hsum
    have : ∀ b, (unitRoot N ^ (k * b))⁻¹ = ((unitRoot N ^ k)⁻¹) ^ b := by
      intro b; rw [inv_pow, pow_mul]
    simp only [this]
    rw [geom_sum_of_pow_eq_one hx]
    by_cases hk0 : k = 0
    · subst hk0; simp [coordMul_one]
    · have hne : (unitRoot N ^ k)⁻¹ ≠ 1 := by
        rw [Ne, inv_eq_one]
        exact (isPrimitiveRoot_unitRoot hN).pow_ne_one_of_pos_of_lt hk0 (Finset.mem_range.1 hk)
      simp [hne, hk0]
  rw [Finset.sum_congr rfl hk, Finset.sum_ite_eq' (Finset.range N) 0]
  simp only [Finset.mem_range, Nat.pos_of_ne_zero hN, ite_true]
  field_simp

omit [Fintype ι] in
theorem isotypic_coordMul (i : ι) {N : ℕ} (b : ℕ) (φ : (ι → ℂ) → ℂ) (w : ι → ℂ) :
    isotypic i N b φ (coordMul i (unitRoot N) w) = unitRoot N ^ b * isotypic i N b φ w := by
  simp only [isotypic, coordMul_coordMul]
  set ζ := unitRoot N
  set g : ℕ → ℂ := fun k => (ζ ^ (k * b))⁻¹ * φ (coordMul i (ζ ^ k) w) with hg
  have hshift : ∀ k, (ζ ^ (k * b))⁻¹ * φ (coordMul i (ζ ^ k * ζ) w) = ζ ^ b * g (k + 1) := by
    intro k
    have hb : ζ ^ b ≠ 0 := pow_ne_zero _ (unitRoot_ne_zero N)
    have hpow : ζ ^ k * ζ = ζ ^ (k + 1) := (pow_succ ζ k).symm
    have hinv : (ζ ^ ((k + 1) * b))⁻¹ = (ζ ^ (k * b))⁻¹ * (ζ ^ b)⁻¹ := by
      rw [add_mul, one_mul, pow_add, mul_inv]
    simp only [hg, hpow, hinv]
    calc _ = (ζ ^ b * (ζ ^ b)⁻¹) * ((ζ ^ (k * b))⁻¹ * φ (coordMul i (ζ ^ (k + 1)) w)) := by
          rw [mul_inv_cancel₀ hb, one_mul]
      _ = _ := by ring
  simp only [hshift, ← Finset.mul_sum]
  have hcyc : ∑ k ∈ Finset.range N, g (k + 1) = ∑ k ∈ Finset.range N, g k := by
    have h1 := Finset.sum_range_succ' g N
    have h2 := Finset.sum_range_succ g N
    have hgN : g N = g 0 := by
      simp only [hg, pow_mul, unitRoot_pow_self, one_pow, ζ, inv_one, pow_zero]
    linear_combination h2 - h1 + hgN
  rw [hcyc]
  ring

theorem differentiableOn_isotypic (i : ι) {N : ℕ} (b : ℕ) {U : Set (ι → ℂ)} (hU : IsOpen U)
    {φ : (ι → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hinv : ∀ k : ℕ, ∀ w ∈ U, coordMul i (unitRoot N ^ k) w ∈ U) :
    DifferentiableOn ℂ (isotypic i N b φ) U := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  unfold isotypic
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro k _
  apply DifferentiableAt.const_mul
  exact (hφ.differentiableAt (hU.mem_nhds (hinv k w hw))).comp w
    ((differentiable_coordMul i _) w)

/-! ### Division by a power of a coordinate -/

/-- A one-variable germ `g` at `0` with `g (ζ u) = ζ ^ b g u`, where `ζ` is a primitive `N`-th
root of unity and `b < N`, is `u ^ b` times an analytic germ. -/
theorem exists_pow_mul_of_equivariant {g : ℂ → ℂ} {N b : ℕ} (hb : b < N)
    (hg : AnalyticAt ℂ g 0)
    (heq : ∀ᶠ u in 𝓝 0, g (unitRoot N * u) = unitRoot N ^ b * g u) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ ∀ᶠ u in 𝓝 0, g u = u ^ b * h u := by
  by_cases hz : ∀ᶠ u in 𝓝 0, g u = 0
  · exact ⟨0, analyticAt_const, hz.mono fun u hu => by simp [hu]⟩
  obtain ⟨n, h, han, hne, hev⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.2 hz
  set ζ := unitRoot N
  have hζ0 : ζ ≠ 0 := unitRoot_ne_zero N
  -- compare the leading coefficients of both sides of the equivariance
  have hcont : Tendsto (fun u => ζ * u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ζ).tendsto (0 : ℂ)
  have hev' : ∀ᶠ u in 𝓝 0, g (ζ * u) = (ζ * u) ^ n * h (ζ * u) := by
    have := hcont.eventually hev
    simpa using this
  have hpunct : ∀ᶠ u in 𝓝[≠] 0, ζ ^ n * h (ζ * u) = ζ ^ b * h u := by
    filter_upwards [nhdsWithin_le_nhds (heq.and (hev.and hev')), self_mem_nhdsWithin]
      with u ⟨h1, h2, h3⟩ hu
    have hu0 : u ^ n ≠ 0 := pow_ne_zero _ hu
    rw [h3, h2, sub_zero, smul_eq_mul, mul_pow] at h1
    have : u ^ n * (ζ ^ n * h (ζ * u)) = u ^ n * (ζ ^ b * h u) := by linear_combination h1
    exact mul_left_cancel₀ hu0 this
  have hlim1 : Tendsto (fun u => ζ ^ n * h (ζ * u)) (𝓝[≠] 0) (𝓝 (ζ ^ n * h 0)) := by
    have : ContinuousAt (fun u => ζ ^ n * h (ζ * u)) 0 := by
      apply ContinuousAt.mul continuousAt_const
      have hc : ContinuousAt h (ζ * 0) := by simpa using han.continuousAt
      exact hc.comp (continuous_const_mul ζ).continuousAt
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun u => ζ ^ b * h u) (𝓝[≠] 0) (𝓝 (ζ ^ b * h 0)) :=
    ((continuousAt_const.mul han.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hcoef : ζ ^ n * h 0 = ζ ^ b * h 0 :=
    tendsto_nhds_unique (hlim1.congr' hpunct) hlim2
  have hpow : ζ ^ n = ζ ^ b := mul_right_cancel₀ hne hcoef
  have hmod : ζ ^ (n % N) = ζ ^ b := by
    rw [← hpow, ← Nat.mod_add_div n N, pow_add, pow_mul, unitRoot_pow_self, one_pow, mul_one,
      Nat.mod_add_div]
  have hnb : n % N = b := unitRoot_pow_inj (Nat.mod_lt _ (by omega)) hb hmod
  have hbn : b ≤ n := hnb ▸ Nat.mod_le n N
  refine ⟨fun u => u ^ (n - b) * h u, (analyticAt_id.pow _).mul han, ?_⟩
  filter_upwards [hev] with u hu
  rw [hu, sub_zero, smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hbn]

omit [Fintype ι] in
theorem differentiableAt_update (q : ι → ℂ) (i : ι) (u : ℂ) :
    DifferentiableAt ℂ (fun x : ℂ => update q i x) u :=
  (hasFDerivAt_update q u).differentiableAt

/-- Changing the coordinate `i` of a point `q` of the closed ball of radius `r` around a point
`p` of the hyperplane `{w i = 0}` to a value of norm at most `r` stays in that ball. -/
theorem update_mem_closedBall {p q : ι → ℂ} {i : ι} (hp : p i = 0) {r : ℝ}
    (hq : dist q p ≤ r) {u : ℂ} (hu : ‖u‖ ≤ r) : update q i u ∈ closedBall p r := by
  rw [mem_closedBall, dist_pi_le_iff ((norm_nonneg u).trans hu)]
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [hp, dist_eq_norm] using hu
  · rw [update_of_ne hj]
    exact (dist_le_pi_dist q p j).trans hq

/-- **Division by a power of a coordinate.** A holomorphic function on an open set on which
multiplication of the coordinate `i` by `exp (2πi/N)` acts by `exp (2πi b/N)`, with `b < N`, is
`w i ^ b` times a holomorphic function. -/
theorem exists_differentiableOn_pow_mul {U : Set (ι → ℂ)} (hU : IsOpen U) (i : ι) {N b : ℕ}
    (hb : b < N) {φ : (ι → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (heq : ∀ w ∈ U, φ (coordMul i (unitRoot N) w) = unitRoot N ^ b * φ w) :
    ∃ ϑ : (ι → ℂ) → ℂ, DifferentiableOn ℂ ϑ U ∧ ∀ w ∈ U, φ w = w i ^ b * ϑ w := by
  set ζ := unitRoot N
  let ℓ : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hℓ : ∀ w, ℓ w = w i := fun w => rfl
  have hUi : IsOpen (U ∩ {w : ι → ℂ | ℓ w ≠ 0}) :=
    hU.inter (isOpen_ne_fun (continuous_apply i) continuous_const)
  set ϑ₀ : (ι → ℂ) → ℂ := fun w => φ w / w i ^ b with hϑ₀
  have hd : DifferentiableOn ℂ ϑ₀ (U ∩ {w | ℓ w ≠ 0}) := by
    intro w hw
    have h1 : DifferentiableWithinAt ℂ φ (U ∩ {w | ℓ w ≠ 0}) w := hφ.mono inter_subset_left w hw
    have h2 : DifferentiableWithinAt ℂ (fun w : ι → ℂ => w i ^ b) (U ∩ {w | ℓ w ≠ 0}) w :=
      ((differentiableAt_apply i w).fun_pow b).differentiableWithinAt
    have h3 := h1.fun_mul (h2.fun_inv (pow_ne_zero _ hw.2))
    simpa only [hϑ₀, div_eq_mul_inv] using h3
  have hbd : ∀ p ∈ U, ∃ B, ∀ᶠ q in 𝓝 p, ℓ q ≠ 0 → ‖ϑ₀ q‖ ≤ B := by
    intro p hp
    by_cases hpi : p i = 0
    · -- maximum modulus on discs in the coordinate `i`
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
      have hr : 0 < ε / 2 := half_pos hε
      have hcl : closedBall p (ε / 2) ⊆ U :=
        (closedBall_subset_ball (half_lt_self hε)).trans hεU
      obtain ⟨M, hM⟩ := (isCompact_closedBall p (ε / 2)).exists_bound_of_continuousOn
        (hφ.continuousOn.mono hcl)
      refine ⟨M / (ε / 2) ^ b, ?_⟩
      filter_upwards [ball_mem_nhds p hr] with q hq hqi
      have hqp : dist q p ≤ ε / 2 := (mem_ball.1 hq).le
      set g : ℂ → ℂ := fun u => φ (update q i u) with hg
      have hmem : ∀ u : ℂ, ‖u‖ ≤ ε / 2 → update q i u ∈ closedBall p (ε / 2) := fun u hu =>
        update_mem_closedBall hpi hqp hu
      have hgd : ∀ u : ℂ, ‖u‖ ≤ ε / 2 → DifferentiableAt ℂ g u := fun u hu =>
        (hφ.differentiableAt (hU.mem_nhds (hcl (hmem u hu)))).comp u
          (differentiableAt_update q i u)
      have hgeq : ∀ u : ℂ, ‖u‖ ≤ ε / 2 → g (ζ * u) = ζ ^ b * g u := by
        intro u hu
        have h1 := heq _ (hcl (hmem u hu))
        have h2 : coordMul i ζ (update q i u) = update q i (ζ * u) := by
          simp [coordMul]
        rw [h2] at h1
        exact h1
      have hga : AnalyticAt ℂ g 0 :=
        DifferentiableOn.analyticAt (s := ball 0 (ε / 2))
          (fun u hu => (hgd u (by simpa using (mem_ball.1 hu).le)).differentiableWithinAt)
          (ball_mem_nhds 0 hr)
      obtain ⟨h, han, hev⟩ := exists_pow_mul_of_equivariant hb hga
        (by
          filter_upwards [ball_mem_nhds (0 : ℂ) hr] with u hu
          exact hgeq u (by simpa using (mem_ball.1 hu).le))
      set G : ℂ → ℂ := fun u => if u = 0 then h 0 else g u / u ^ b with hG
      have hGd : ∀ u : ℂ, ‖u‖ ≤ ε / 2 → DifferentiableAt ℂ G u := by
        intro u hu
        by_cases hu0 : u = 0
        · subst hu0
          refine han.differentiableAt.congr_of_eventuallyEq ?_
          filter_upwards [hev] with v hv
          by_cases hv0 : v = 0
          · simp [hG, hv0]
          · simp only [hG, hv0, ite_false, hv]
            field_simp
        · have hev' : G =ᶠ[𝓝 u] fun v => g v / v ^ b := by
            filter_upwards [isOpen_ne.mem_nhds hu0] with v hv
            simp [hG, hv]
          refine DifferentiableAt.congr_of_eventuallyEq ?_ hev'
          exact (hgd u hu).fun_div (differentiableAt_pow b) (pow_ne_zero _ hu0)
      have hGc : DiffContOnCl ℂ G (ball 0 (ε / 2)) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball _ hr.ne']
        intro u hu
        exact (hGd u (by simpa using hu)).differentiableWithinAt
      have hfr : ∀ u ∈ frontier (ball (0 : ℂ) (ε / 2)), ‖G u‖ ≤ M / (ε / 2) ^ b := by
        intro u hu
        rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hu
        have hu0 : u ≠ 0 := by
          rintro rfl
          simp at hu
          linarith
        simp only [hG, hu0, ite_false, norm_div, norm_pow, hu]
        exact div_le_div_of_nonneg_right (hM _ (hmem u hu.le)) (pow_nonneg hr.le b)
      have hqi' : q i ∈ closure (ball (0 : ℂ) (ε / 2)) := by
        rw [closure_ball _ hr.ne', mem_closedBall_zero_iff]
        simpa [hpi, dist_eq_norm] using (dist_le_pi_dist q p i).trans hqp
      have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hGc hfr hqi'
      have hqi0 : q i ≠ 0 := hqi
      simpa [hG, hqi0, g, ϑ₀] using this
    · -- off the hyperplane `ϑ₀` is continuous
      have hc : ContinuousAt ϑ₀ p :=
        (hd.differentiableAt (hUi.mem_nhds ⟨hp, hpi⟩)).continuousAt
      exact ⟨‖ϑ₀ p‖ + 1,
        (hc.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun q hq _ => hq.le⟩
  obtain ⟨F, hF, hFeq⟩ := exists_differentiableOn_extension_of_ne_zero hU ℓ hd hbd
  refine ⟨F, hF, ?_⟩
  refine eqOn_of_coord_ne_zero hU i hφ.continuousOn
    (((continuous_apply i).pow b).continuousOn.mul hF.continuousOn) ?_
  intro w hw hwi
  rw [hFeq ⟨hw, hwi⟩, hϑ₀]
  field_simp

/-! ### Descent along the power of a coordinate -/

omit [Fintype ι] in
theorem coordPow_coordMul_unitRoot_pow (i : ι) (N k : ℕ) (w : ι → ℂ) :
    coordPow i N (coordMul i (unitRoot N ^ k) w) = coordPow i N w :=
  coordPow_coordMul i (by rw [← pow_mul, mul_comm, pow_mul, unitRoot_pow_self, one_pow]) w

omit [Fintype ι] in
theorem coordPow_update (i : ι) (N : ℕ) (z : ι → ℂ) {u : ℂ} (hu : u ^ N = z i) :
    coordPow i N (update z i u) = z := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [coordPow, hu]
  · simp [coordPow, update_of_ne hj]

omit [Fintype ι] in
/-- Invariance under multiplication of the coordinate `i` by `exp (2πi/N)` gives invariance
under its powers. -/
theorem invariant_unitRoot_pow {i : ι} {N : ℕ} {U : Set (ι → ℂ)} {ϑ : (ι → ℂ) → ℂ}
    (hU : ∀ w ∈ U, coordMul i (unitRoot N) w ∈ U)
    (hinv : ∀ w ∈ U, ϑ (coordMul i (unitRoot N) w) = ϑ w) (k : ℕ) :
    ∀ w ∈ U, ϑ (coordMul i (unitRoot N ^ k) w) = ϑ w ∧ coordMul i (unitRoot N ^ k) w ∈ U := by
  induction k with
  | zero => intro w hw; simp [coordMul_one, hw]
  | succ k ih =>
    intro w hw
    obtain ⟨h1, h2⟩ := ih w hw
    rw [pow_succ', ← coordMul_coordMul]
    exact ⟨(hinv _ h2).trans h1, hU _ h2⟩

/-- Two complex numbers with the same `N`-th power, the second nonzero, differ by a power of
`exp (2πi/N)`. -/
theorem exists_unitRoot_pow_mul {N : ℕ} (hN : N ≠ 0) {u v : ℂ} (hv : v ≠ 0)
    (h : u ^ N = v ^ N) : ∃ k < N, u = unitRoot N ^ k * v := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨k, hkN, hk⟩ := (isPrimitiveRoot_unitRoot hN).eq_pow_of_pow_eq_one (ξ := u / v)
    (by rw [div_pow, h, div_self (pow_ne_zero _ hv)])
  exact ⟨k, hkN, by rw [hk]; field_simp⟩

/-- **Descent.** A holomorphic function on the preimage of an open set `Ω` under the `N`-th power
of the coordinate `i`, invariant under multiplication of that coordinate by `exp (2πi/N)`, is the
pullback of a holomorphic function on `Ω`. -/
theorem exists_differentiableOn_comp_coordPow {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (i : ι)
    {N : ℕ} (hN : N ≠ 0) {ϑ : (ι → ℂ) → ℂ} (hϑ : DifferentiableOn ℂ ϑ (coordPow i N ⁻¹' Ω))
    (hinv : ∀ w ∈ coordPow i N ⁻¹' Ω, ϑ (coordMul i (unitRoot N) w) = ϑ w) :
    ∃ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω ∧
      ∀ w ∈ coordPow i N ⁻¹' Ω, ϑ w = h (coordPow i N w) := by
  set U := coordPow i N ⁻¹' Ω with hUdef
  have hUo : IsOpen U := hΩ.preimage (continuous_coordPow i N)
  have hUinv : ∀ w ∈ U, coordMul i (unitRoot N) w ∈ U := fun w hw => by
    show coordPow i N _ ∈ Ω
    rw [coordPow_coordMul i (unitRoot_pow_self N)]
    exact hw
  have hinvk := invariant_unitRoot_pow hUinv hinv
  let ℓ : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hΩi : IsOpen (Ω ∩ {z : ι → ℂ | ℓ z ≠ 0}) :=
    hΩ.inter (isOpen_ne_fun (continuous_apply i) continuous_const)
  have hρ : ∀ x : ℂ, (x ^ (N⁻¹ : ℂ)) ^ N = x := fun x => Complex.cpow_nat_inv_pow x hN
  set h₀ : (ι → ℂ) → ℂ := fun z => ϑ (update z i (z i ^ (N⁻¹ : ℂ))) with hh₀
  have hkey : ∀ z ∈ Ω, z i ≠ 0 → ∀ u : ℂ, u ^ N = z i → ϑ (update z i u) = h₀ z := by
    intro z hz hzi u hu
    have hρ0 : z i ^ (N⁻¹ : ℂ) ≠ 0 := fun h0 => hzi (by rw [← hρ (z i), h0, zero_pow hN])
    obtain ⟨k, -, hk⟩ := exists_unitRoot_pow_mul hN hρ0 (hu.trans (hρ (z i)).symm)
    have hmem : update z i (z i ^ (N⁻¹ : ℂ)) ∈ U := by
      show coordPow i N _ ∈ Ω
      rw [coordPow_update i N z (hρ _)]
      exact hz
    have : update z i u = coordMul i (unitRoot N ^ k) (update z i (z i ^ (N⁻¹ : ℂ))) := by
      simp [coordMul, hk]
    rw [this]
    exact (hinvk k _ hmem).1
  have hd : DifferentiableOn ℂ h₀ (Ω ∩ {z | ℓ z ≠ 0}) := by
    intro z0 hz0
    have hc : z0 i ≠ 0 := hz0.2
    set σ : ℂ → ℂ := fun x => z0 i ^ (N⁻¹ : ℂ) * (x / z0 i) ^ (N⁻¹ : ℂ) with hσdef
    have hσ : ∀ x, σ x ^ N = x := fun x => by
      simp only [hσdef, mul_pow, hρ]
      field_simp
    have hev : h₀ =ᶠ[𝓝 z0] fun z => ϑ (update z i (σ (z i))) := by
      filter_upwards [hΩi.mem_nhds hz0] with z hz
      exact (hkey z hz.1 hz.2 _ (hσ (z i))).symm
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
    have hσd : DifferentiableAt ℂ σ (z0 i) := by
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.cpow_const (differentiableAt_id.div_const _)
      simp [div_self hc]
    have hmem : update z0 i (σ (z0 i)) ∈ U := by
      show coordPow i N _ ∈ Ω
      rw [coordPow_update i N z0 (hσ _)]
      exact hz0.1
    exact (hϑ.differentiableAt (hUo.mem_nhds hmem)).comp z0 (differentiableAt_update_comp i hσd)
  have hbd : ∀ p ∈ Ω, ∃ B, ∀ᶠ q in 𝓝 p, ℓ q ≠ 0 → ‖h₀ q‖ ≤ B := by
    intro p hp
    have hc : ContinuousAt h₀ p := by
      by_cases hpi : p i = 0
      · have hp' : update p i (p i ^ (N⁻¹ : ℂ)) = p := by
          rw [hpi, Complex.zero_cpow (inv_ne_zero (Nat.cast_ne_zero.2 hN)), ← hpi,
            update_eq_self]
        have hpU : update p i (p i ^ (N⁻¹ : ℂ)) ∈ U := by
          show coordPow i N _ ∈ Ω
          rw [coordPow_update i N p (hρ _)]
          exact hp
        have hcont : ContinuousAt (fun z : ι → ℂ => update z i (z i ^ (N⁻¹ : ℂ))) p := by
          have hre : (0 : ℝ) < (N⁻¹ : ℂ).re := by
            have : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
            simpa using this
          exact continuousAt_update_comp i (g := fun x : ℂ => x ^ (N⁻¹ : ℂ))
            (Complex.continuousAt_cpow_const_of_re_pos (by simp [hpi]) hre)
        exact ContinuousAt.comp (f := fun z : ι → ℂ => update z i (z i ^ (N⁻¹ : ℂ))) (x := p)
          (hϑ.continuousOn.continuousAt (hUo.mem_nhds hpU)) hcont
      · exact (hd.differentiableAt (hΩi.mem_nhds ⟨hp, hpi⟩)).continuousAt
    exact ⟨‖h₀ p‖ + 1,
      (hc.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun q hq _ => hq.le⟩
  obtain ⟨h, hh, hheq⟩ := exists_differentiableOn_extension_of_ne_zero hΩ ℓ hd hbd
  refine ⟨h, hh, ?_⟩
  have hcont2 : ContinuousOn (fun w => h (coordPow i N w)) U :=
    hh.continuousOn.comp (continuous_coordPow i N).continuousOn fun w hw => hw
  refine eqOn_of_coord_ne_zero hUo i hϑ.continuousOn hcont2 ?_
  intro w hw hwi
  have hz : coordPow i N w ∈ Ω ∩ {z | ℓ z ≠ 0} :=
    ⟨hw, by simp [ℓ, coordPow, hwi]⟩
  rw [hheq hz]
  have := hkey (coordPow i N w) hw hz.2 (w i) (by simp [coordPow])
  rw [← this]
  congr 1
  simp [coordPow]

/-! ### Decomposition along one coordinate -/

/-- A holomorphic function on the preimage of an open set `Ω` under the `N`-th power of the
coordinate `i` is `∑_{b < N} w i ^ b * h b (coordPow i N w)` with `h b` holomorphic on `Ω`. -/
theorem exists_sum_pow_mul_comp_coordPow {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (i : ι) {N : ℕ}
    (hN : N ≠ 0) {φ : (ι → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ (coordPow i N ⁻¹' Ω)) :
    ∃ h : ℕ → (ι → ℂ) → ℂ, (∀ b, DifferentiableOn ℂ (h b) Ω) ∧
      ∀ w ∈ coordPow i N ⁻¹' Ω,
        φ w = ∑ b ∈ Finset.range N, w i ^ b * h b (coordPow i N w) := by
  set U := coordPow i N ⁻¹' Ω with hUdef
  have hUo : IsOpen U := hΩ.preimage (continuous_coordPow i N)
  have hUk : ∀ k : ℕ, ∀ w ∈ U, coordMul i (unitRoot N ^ k) w ∈ U := fun k w hw => by
    show coordPow i N _ ∈ Ω
    rw [coordPow_coordMul_unitRoot_pow]
    exact hw
  have hU1 : ∀ w ∈ U, coordMul i (unitRoot N) w ∈ U := fun w hw => by
    simpa using hUk 1 w hw
  have hcomp : ∀ b : ℕ, ∃ hb : (ι → ℂ) → ℂ, DifferentiableOn ℂ hb Ω ∧
      ∀ w ∈ U, b < N → isotypic i N b φ w = w i ^ b * hb (coordPow i N w) := by
    intro b
    by_cases hbN : b < N
    swap
    · exact ⟨0, differentiableOn_const 0, fun w _ h => absurd h hbN⟩
    obtain ⟨ϑ, hϑ, hϑeq⟩ := exists_differentiableOn_pow_mul hUo i hbN
      (differentiableOn_isotypic i b hUo hφ hUk) (fun w _ => isotypic_coordMul i b φ w)
    have hinv : ∀ w ∈ U, ϑ (coordMul i (unitRoot N) w) = ϑ w := by
      have h1 : ContinuousOn (fun w => ϑ (coordMul i (unitRoot N) w)) U :=
        hϑ.continuousOn.comp (differentiable_coordMul i _).continuous.continuousOn hU1
      refine eqOn_of_coord_ne_zero hUo i h1 hϑ.continuousOn ?_
      intro w hw hwi
      have e1 := hϑeq _ (hU1 w hw)
      rw [isotypic_coordMul, hϑeq w hw] at e1
      have hci : (coordMul i (unitRoot N) w) i = unitRoot N * w i := by simp [coordMul]
      rw [hci, mul_pow] at e1
      have hne : unitRoot N ^ b * w i ^ b ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (unitRoot_ne_zero N)) (pow_ne_zero _ hwi)
      exact mul_left_cancel₀ hne (by linear_combination -e1)
    obtain ⟨h, hh, hheq⟩ := exists_differentiableOn_comp_coordPow hΩ i hN hϑ hinv
    exact ⟨h, hh, fun w hw _ => by rw [hϑeq w hw, hheq w hw]⟩
  choose h hh hheq using hcomp
  refine ⟨h, hh, fun w hw => ?_⟩
  rw [← sum_isotypic i hN φ w]
  exact Finset.sum_congr rfl fun b hb => hheq b w hw (Finset.mem_range.1 hb)

/-! ### Kummer maps and monomials -/

/-- The Kummer map `w ↦ (w i ^ m i)ᵢ`. -/
def kummerMap (m : ι → ℕ) (w : ι → ℂ) : ι → ℂ := fun i => w i ^ m i

/-- The monomial `∏ i, w i ^ b i`. -/
def monomial (b : ι → ℕ) (w : ι → ℂ) : ℂ := ∏ i, w i ^ b i

/-- The exponents `b` with `b i < m i` for all `i`. -/
def exponents (m : ι → ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun i => Finset.range (m i)

/-- Multiplication of each coordinate `i` by the power `k i` of `exp (2πi / m i)`. -/
def rootsMul (m k : ι → ℕ) (w : ι → ℂ) : ι → ℂ := fun i => unitRoot (m i) ^ k i * w i

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_kummerMap (m : ι → ℕ) : Continuous (kummerMap (ι := ι) m) :=
  continuous_pi fun i => (continuous_apply i).pow (m i)

theorem mem_exponents {m b : ι → ℕ} : b ∈ exponents m ↔ ∀ i, b i < m i := by
  simp [exponents, Fintype.mem_piFinset]

theorem exponents_one : exponents (fun _ : ι => 1) = {0} := by
  ext b
  simp [mem_exponents, funext_iff]

omit [Fintype ι] [DecidableEq ι] in
theorem kummerMap_rootsMul (m k : ι → ℕ) (w : ι → ℂ) :
    kummerMap m (rootsMul m k w) = kummerMap m w := by
  funext i
  have h1 : (unitRoot (m i) ^ k i) ^ m i = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, unitRoot_pow_self, one_pow]
  simp only [kummerMap, rootsMul, mul_pow, h1, one_mul]

omit [DecidableEq ι] in
theorem monomial_rootsMul (m k b : ι → ℕ) (w : ι → ℂ) :
    monomial b (rootsMul m k w) = (∏ i, (unitRoot (m i) ^ b i) ^ k i) * monomial b w := by
  simp only [monomial, rootsMul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

theorem monomial_update {b : ι → ℕ} {j : ι} (hb : b j = 0) (c : ℕ) (w : ι → ℂ) :
    monomial (update b j c) w = w j ^ c * monomial b w := by
  unfold monomial
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j (fun i => w i ^ b i)]
  simp only [update_self, hb, pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [update_of_ne (by simpa using hi)]

theorem monomial_coordPow {b : ι → ℕ} {j : ι} (hb : b j = 0) (N : ℕ) (w : ι → ℂ) :
    monomial b (coordPow j N w) = monomial b w := by
  unfold monomial
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst hi
    simp [hb]
  · simp [coordPow, update_of_ne hi]

/-! ### Decomposition along a Kummer map -/

/-- Exponents equal to `m` on `T` and to `1` off `T`. -/
def restrictExponents (m : ι → ℕ) (T : Finset ι) : ι → ℕ := fun i => if i ∈ T then m i else 1

omit [Fintype ι] in
theorem kummerMap_restrictExponents_insert (m : ι → ℕ) {T : Finset ι} {j : ι} (hj : j ∉ T)
    (w : ι → ℂ) :
    kummerMap (restrictExponents m (insert j T)) w =
      kummerMap (restrictExponents m T) (coordPow j (m j) w) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [kummerMap, restrictExponents, coordPow, hj]
  · simp [kummerMap, restrictExponents, coordPow, hi]

theorem exists_sum_monomial_mul_comp_restrict {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {m : ι → ℕ}
    (hm : ∀ i, m i ≠ 0) (T : Finset ι) {φ : (ι → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ (kummerMap (restrictExponents m T) ⁻¹' Ω)) :
    ∃ h : (ι → ℕ) → (ι → ℂ) → ℂ, (∀ b, DifferentiableOn ℂ (h b) Ω) ∧
      ∀ w ∈ kummerMap (restrictExponents m T) ⁻¹' Ω,
        φ w = ∑ b ∈ exponents (restrictExponents m T),
          monomial b w * h b (kummerMap (restrictExponents m T) w) := by
  induction T using Finset.induction_on generalizing Ω φ with
  | empty =>
    have hm1 : restrictExponents m ∅ = fun _ => 1 := by
      funext i; simp [restrictExponents]
    have hk : ∀ w : ι → ℂ, kummerMap (restrictExponents m ∅) w = w := by
      intro w; funext i; simp [kummerMap, hm1]
    refine ⟨fun b => if b = 0 then φ else 0, fun b => ?_, fun w hw => ?_⟩
    · by_cases hb : b = 0
      · simp only [hb, ite_true]
        have : kummerMap (restrictExponents m ∅) ⁻¹' Ω = Ω := by ext w; simp [hk]
        rwa [this] at hφ
      · simp only [hb, ite_false]
        exact differentiableOn_const 0
    · rw [hk, hm1, exponents_one, Finset.sum_singleton]
      simp [monomial]
  | insert j T hj IH =>
    set m₀ := restrictExponents m T
    set m₁ := restrictExponents m (insert j T)
    have hpre : kummerMap m₁ ⁻¹' Ω = coordPow j (m j) ⁻¹' (kummerMap m₀ ⁻¹' Ω) := by
      ext w; simp [m₁, m₀, kummerMap_restrictExponents_insert m hj]
    have hΩ₀ : IsOpen (kummerMap m₀ ⁻¹' Ω) := hΩ.preimage (continuous_kummerMap m₀)
    rw [hpre] at hφ
    obtain ⟨g, hg, hgeq⟩ := exists_sum_pow_mul_comp_coordPow hΩ₀ j (hm j) hφ
    choose h' hh' hh'eq using fun c => IH hΩ (hg c)
    have hm₀j : m₀ j = 1 := by simp [m₀, restrictExponents, hj]
    have hm₁j : m₁ j = m j := by simp [m₁, restrictExponents]
    have hm₀₁ : ∀ i, i ≠ j → m₀ i = m₁ i := fun i hi => by
      simp [m₀, m₁, restrictExponents, hi]
    refine ⟨fun b => h' (b j) (update b j 0), fun b => hh' _ _, fun w hw => ?_⟩
    have hw' : w ∈ coordPow j (m j) ⁻¹' (kummerMap m₀ ⁻¹' Ω) := hpre ▸ hw
    have hκ : kummerMap m₀ (coordPow j (m j) w) = kummerMap m₁ w :=
      (kummerMap_restrictExponents_insert m hj w).symm
    rw [hgeq w hw']
    have hinner : ∀ c ∈ Finset.range (m j), w j ^ c * g c (coordPow j (m j) w) =
        ∑ b' ∈ exponents m₀, w j ^ c * monomial b' w * h' c b' (kummerMap m₁ w) := by
      intro c _
      rw [hh'eq c _ hw', Finset.mul_sum, hκ]
      refine Finset.sum_congr rfl fun b' hb' => ?_
      have hb'j : b' j = 0 := by
        have := mem_exponents.1 hb' j
        omega
      rw [monomial_coordPow hb'j, mul_assoc]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
    refine Finset.sum_bij' (fun x _ => update x.2 j x.1) (fun b _ => (b j, update b j 0))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, b'⟩ hx
      rw [Finset.mem_product, Finset.mem_range, mem_exponents] at hx
      rw [mem_exponents]
      intro i
      by_cases hi : i = j
      · subst hi
        simpa [hm₁j] using hx.1
      · rw [update_of_ne hi, ← hm₀₁ i hi]
        exact hx.2 i
    · intro b hb
      rw [mem_exponents] at hb
      rw [Finset.mem_product, Finset.mem_range, mem_exponents]
      refine ⟨hm₁j ▸ hb j, fun i => ?_⟩
      by_cases hi : i = j
      · subst hi
        simp [hm₀j]
      · show update b j 0 i < m₀ i
        rw [update_of_ne hi, hm₀₁ i hi]
        exact hb i
    · rintro ⟨c, b'⟩ hx
      rw [Finset.mem_product, mem_exponents] at hx
      have hb'j : b' j = 0 := by
        have : b' j < m₀ j := hx.2 j
        rw [hm₀j] at this
        omega
      simp [← hb'j]
    · intro b _
      simp
    · rintro ⟨c, b'⟩ hx
      rw [Finset.mem_product, mem_exponents] at hx
      have hb'j : b' j = 0 := by
        have : b' j < m₀ j := hx.2 j
        rw [hm₀j] at this
        omega
      simp only [update_self, update_idem]
      rw [monomial_update hb'j, show update b' j 0 = b' by rw [← hb'j, update_eq_self]]

/-- **Decomposition along a Kummer map.** For exponents `m i ≥ 1`, a holomorphic function on the
preimage of an open set `Ω` under the Kummer map `w ↦ (w i ^ m i)ᵢ` is
`∑_{b i < m i} (∏ i, w i ^ b i) * h b (w ↦ (w i ^ m i)ᵢ)` with `h b` holomorphic on `Ω`. -/
theorem exists_sum_monomial_mul_comp_kummerMap {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {m : ι → ℕ} (hm : ∀ i, m i ≠ 0) {φ : (ι → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ (kummerMap m ⁻¹' Ω)) :
    ∃ h : (ι → ℕ) → (ι → ℂ) → ℂ, (∀ b, DifferentiableOn ℂ (h b) Ω) ∧
      ∀ w ∈ kummerMap m ⁻¹' Ω, φ w = ∑ b ∈ exponents m, monomial b w * h b (kummerMap m w) := by
  have hmu : restrictExponents m Finset.univ = m := by
    funext i; simp [restrictExponents]
  have := exists_sum_monomial_mul_comp_restrict hΩ hm Finset.univ (φ := φ) (by rwa [hmu])
  rwa [hmu] at this

/-! ### Uniqueness of the decomposition -/

/-- Orthogonality of the characters of `∏ i, ℤ / m i`. -/
theorem sum_exponents_char {m b b₀ : ι → ℕ} (hb : b ∈ exponents m) (hb₀ : b₀ ∈ exponents m) :
    ∑ k ∈ exponents m, ∏ i, (unitRoot (m i) ^ b i * (unitRoot (m i) ^ b₀ i)⁻¹) ^ k i =
      if b = b₀ then ∏ i, (m i : ℂ) else 0 := by
  rw [exponents, ← Finset.prod_univ_sum]
  have hx : ∀ i, (unitRoot (m i) ^ b i * (unitRoot (m i) ^ b₀ i)⁻¹) ^ m i = 1 := by
    intro i
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (b i), mul_comm (b₀ i), pow_mul,
      pow_mul, unitRoot_pow_self, one_pow, one_pow, inv_one, one_mul]
  rw [Finset.prod_congr rfl fun i _ => geom_sum_of_pow_eq_one (hx i), Finset.prod_ite_zero]
  rw [mem_exponents] at hb hb₀
  have hiff : (∀ i ∈ Finset.univ, unitRoot (m i) ^ b i * (unitRoot (m i) ^ b₀ i)⁻¹ = 1) ↔
      b = b₀ := by
    constructor
    · intro h
      funext i
      have := h i (Finset.mem_univ i)
      rw [mul_inv_eq_one₀ (pow_ne_zero _ (unitRoot_ne_zero _))] at this
      exact unitRoot_pow_inj (hb i) (hb₀ i) this
    · rintro rfl i _
      exact mul_inv_cancel₀ (pow_ne_zero _ (unitRoot_ne_zero _))
  simp only [hiff]

/-- **Uniqueness.** If `∑_b (∏ i, w i ^ b i) c b` vanishes at all the points obtained from `w` by
multiplying the coordinates by roots of unity of orders `m i`, and `w i ≠ 0` whenever `m i > 1`,
then all `c b` vanish. -/
theorem eq_zero_of_sum_monomial_rootsMul {m : ι → ℕ} {w : ι → ℂ} (hw : ∀ i, 1 < m i → w i ≠ 0)
    {c : (ι → ℕ) → ℂ}
    (h : ∀ k ∈ exponents m, ∑ b ∈ exponents m, monomial b (rootsMul m k w) * c b = 0) :
    ∀ b ∈ exponents m, c b = 0 := by
  intro b₀ hb₀
  have hsum : ∑ k ∈ exponents m, (∏ i, ((unitRoot (m i) ^ b₀ i)⁻¹) ^ k i) *
      ∑ b ∈ exponents m, monomial b (rootsMul m k w) * c b = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [h k hk, mul_zero]
  have hcalc : ∑ k ∈ exponents m, (∏ i, ((unitRoot (m i) ^ b₀ i)⁻¹) ^ k i) *
      ∑ b ∈ exponents m, monomial b (rootsMul m k w) * c b =
      ∑ b ∈ exponents m, (if b = b₀ then ∏ i, (m i : ℂ) else 0) * (monomial b w * c b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← sum_exponents_char hb hb₀, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [monomial_rootsMul]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [hcalc] at hsum
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hb₀, ite_true] at hsum
  rw [mem_exponents] at hb₀
  have hm : (∏ i, (m i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (by have := hb₀ i; omega)
  have hmono : monomial b₀ w ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases hbi : b₀ i = 0
    · simp [hbi]
    · exact pow_ne_zero _ (hw i (by have := hb₀ i; omega))
  have := mul_eq_zero.1 hsum
  rcases this with h1 | h2
  · exact absurd h1 hm
  · exact (mul_eq_zero.1 h2).resolve_left hmono

/-- Points with the same image under the Kummer map differ by roots of unity. -/
theorem exists_rootsMul_of_kummerMap_eq {m : ι → ℕ} (hm : ∀ i, m i ≠ 0) {w w' : ι → ℂ}
    (h : kummerMap m w' = kummerMap m w) : ∃ k ∈ exponents m, w' = rootsMul m k w := by
  have : ∀ i, ∃ k < m i, w' i = unitRoot (m i) ^ k * w i := by
    intro i
    have hi : w' i ^ m i = w i ^ m i := congrFun h i
    by_cases hwi : w i = 0
    · refine ⟨0, Nat.pos_of_ne_zero (hm i), ?_⟩
      rw [hwi, zero_pow (hm i)] at hi
      simp [hwi, pow_eq_zero_iff (hm i) |>.1 hi]
    · exact exists_unitRoot_pow_mul (hm i) hwi hi
  choose k hk hkw using this
  exact ⟨k, mem_exponents.2 hk, funext hkw⟩

end Langlands.Analysis.SeveralComplex
