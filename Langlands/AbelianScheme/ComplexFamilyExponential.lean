import Langlands.AbelianScheme.ComplexFamilyLocalLaw

/-! # Exponentials of the fibres of complex abelian families near a point -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open Set Filter Topology Metric
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.ComplexFamily

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.AdaptedChart Langlands.Analysis.LocalGroupLaw

attribute [local instance] rationalSchemeTopology

theorem exists_nat_bound {x c : ℝ} (hc : 0 < c) : ∃ N : ℕ, 0 < N ∧ x ≤ N * c := by
  refine ⟨⌈x / c⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have h1 : x / c ≤ ⌈x / c⌉₊ := Nat.le_ceil _
  rw [div_le_iff₀ hc] at h1
  have h2 : (⌈x / c⌉₊ : ℝ) * c ≤ ((⌈x / c⌉₊ + 1 : ℕ) : ℝ) * c :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hc.le
  linarith

theorem norm_natCast_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ)
    (v : E) : ‖((N : ℂ)⁻¹) • v‖ = ‖v‖ / N := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]

theorem norm_natCast_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ)
    (v : E) : ‖(k : ℂ) • v‖ = k * ‖v‖ := by
  rw [norm_smul, Complex.norm_natCast]

theorem dist_pair_lt {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {x x₀ : X} {a : Y} {δ : ℝ} (hx : dist x x₀ < δ) (ha : ‖a‖ < δ) :
    dist (x, a) (x₀, (0 : Y)) < δ := by
  rw [Prod.dist_eq, dist_zero_right]
  exact max_lt hx ha

variable {S : Over ComplexBase} {A : AbelianScheme S.left} {p : RationalPoint ℂ S}

namespace ChartData

variable (D : ChartData A p)

/-- Uniform constants for the local group law of the adapted chart: a parameter ball of radius
`ε` and a fibre ball of radius `r` on which the law is uniform and computes the fibre groups. -/
structure Window where
  /-- The radius of the parameter ball. -/
  ε : ℝ
  /-- The radius of the fibre ball. -/
  r : ℝ
  /-- The defect constant of the uniform law. -/
  C : ℝ
  ε_pos : 0 < ε
  uniform : UniformLaw D.law (ball D.s₀ ε) r C
  ball_sub : ball D.s₀ ε ⊆ D.cS.chart.homeomorph.target
  mem_target : ∀ s ∈ ball D.s₀ ε, ∀ a : D.K, ‖a‖ ≤ r →
    (s, a) ∈ D.sub.chart.target ∧ D.sub.chart.symm (s, a) ∈ D.cA.chart.homeomorph.target
  fpt_eq : ∀ s ∈ ball D.s₀ ε, ∀ a : D.K, ‖a‖ ≤ r → D.fpt (s, a) = D.Pt (s, a)
  Pt_zero : ∀ s ∈ ball D.s₀ ε, D.Pt (s, 0) = D.cS.ofCoord s ≫ zeroSec A
  pt_law : ∀ s ∈ ball D.s₀ ε, ∀ a b : D.K, ‖a‖ ≤ r → ‖b‖ ≤ r →
    D.pt (D.cS.ofCoord s) (D.law s a b) = D.pt (D.cS.ofCoord s) a + D.pt (D.cS.ofCoord s) b
  contDiffAt_chart : ∀ s ∈ ball D.s₀ ε, ∀ a : D.K, ‖a‖ ≤ r →
    ContDiffAt ℂ 2 D.sub.chart (D.sub.chart.symm (s, a))

theorem nonempty_window [IsSeparated S.hom] : Nonempty D.Window := by
  obtain ⟨ε₀, hε₀, r₀, C, hU⟩ := D.isLocalCommGroupLaw.exists_uniformLaw
  have e1 : ∀ᶠ x : (Fin D.m → ℂ) × D.K in 𝓝 (D.s₀, 0),
      x ∈ D.sub.chart.target ∧ D.sub.chart.symm x ∈ D.cA.chart.homeomorph.target :=
    D.sub.eventually_mem_target.and (D.tendsto_chart_symm.eventually_mem
      (D.cA.chart.homeomorph.open_target.mem_nhds D.sec_s₀_mem_target))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 e1
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 D.eventually_Pt_zero
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.eventually_nhds_iff.1 D.eventually_pt_law
  obtain ⟨δ₄, hδ₄, h₄⟩ := Metric.eventually_nhds_iff.1 D.eventually_fpt_eq
  obtain ⟨δ₅, hδ₅, h₅⟩ := Metric.eventually_nhds_iff.1 D.eventually_mem_targetS
  have hcd : ContDiffAt ℂ 2 D.sub.chart (D.sec D.s₀) := D.sub.contDiffAt_toChart
  have e6 : ∀ᶠ x : (Fin D.m → ℂ) × D.K in 𝓝 (D.s₀, 0),
      ContDiffAt ℂ 2 D.sub.chart (D.sub.chart.symm x) :=
    D.tendsto_chart_symm.eventually (hcd.eventually (by simp))
  obtain ⟨δ₆, hδ₆, h₆⟩ := Metric.eventually_nhds_iff.1 e6
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4, hδ5, hδ6⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧
      δ ≤ δ₄ ∧ δ ≤ δ₅ ∧ δ ≤ δ₆ :=
    ⟨min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min δ₅ δ₆),
      lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)) (lt_min hδ₅ hδ₆),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, hε, hεε₀, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ δ :=
    ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r, hr, hrr₀, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r < δ :=
    ⟨min r₀ (δ / 2), lt_min hU.r_pos (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hball : ∀ s ∈ ball D.s₀ ε, dist s D.s₀ < δ :=
    fun s hs => (mem_ball.1 hs).trans_le hεδ
  have key : ∀ s ∈ ball D.s₀ ε, ∀ a : D.K, ‖a‖ ≤ r → dist (s, a) (D.s₀, (0 : D.K)) < δ :=
    fun s hs a ha => dist_pair_lt (hball s hs) (ha.trans_lt hrδ)
  refine ⟨⟨ε, r, C, hε, hU.mono (ball_subset_ball hεε₀) hr hrr₀, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun s hs => @h₅ s ((hball s hs).trans_le hδ5)
  · exact fun s hs a ha => @h₁ (s, a) ((key s hs a ha).trans_le hδ1)
  · exact fun s hs a ha => @h₄ (s, a) ((key s hs a ha).trans_le hδ4)
  · exact fun s hs => @h₂ s ((hball s hs).trans_le hδ2)
  · exact fun s hs a b ha hb => @h₃ (s, a, b) ((dist_triple_lt (hball s hs) (ha.trans_lt hrδ)
      (hb.trans_lt hrδ)).trans_le hδ3)
  · exact fun s hs a ha => @h₆ (s, a) ((key s hs a ha).trans_le hδ6)

/-- The exponential of the fibre over `q`, computed with `N`-fold multiplication. -/
def expN (q : RationalPoint ℂ S) (N : ℕ) (v : D.K) : ComplexPoints (complexAbelianFiber A q) :=
  N • D.pt q (localExp D.law (D.cS.toCoord q) ((N : ℂ)⁻¹ • v))

theorem continuousOn_crd :
    ContinuousOn D.crd (D.cA.source ∩ D.cA.toCoord ⁻¹' D.sub.chart.source) :=
  D.sub.chart.continuousOn.comp (D.cA.continuousOn_toCoord.mono inter_subset_left)
    fun _ hz => hz.2

theorem Pt_crd {z : RationalPoint ℂ (complexAbelianTotal A)}
    (hz : z ∈ D.cA.source ∩ D.cA.toCoord ⁻¹' D.sub.chart.source) : D.Pt (D.crd z) = z := by
  change D.cA.ofCoord (D.sub.chart.symm (D.sub.chart (D.cA.toCoord z))) = z
  rw [D.sub.chart.left_inv hz.2, D.cA.ofCoord_toCoord hz.1]

namespace Window

variable {D} (W : D.Window)

/-! ### The base neighbourhood -/

/-- The points of the base whose coordinates lie in the parameter ball. -/
def qball : Set (RationalPoint ℂ S) := D.cS.source ∩ D.cS.toCoord ⁻¹' ball D.s₀ W.ε

theorem isOpen_qball : IsOpen W.qball :=
  D.cS.continuousOn_toCoord.isOpen_inter_preimage D.cS.isOpen_source isOpen_ball

theorem mem_qball : p ∈ W.qball := ⟨D.memS, mem_ball_self W.ε_pos⟩

theorem ofCoord_toCoord {q : RationalPoint ℂ S} (hq : q ∈ W.qball) :
    D.cS.ofCoord (D.cS.toCoord q) = q :=
  D.cS.ofCoord_toCoord hq.1

theorem toCoord_ofCoord {s : Fin D.m → ℂ} (hs : s ∈ ball D.s₀ W.ε) :
    D.cS.toCoord (D.cS.ofCoord s) = s :=
  D.cS.toCoord_ofCoord (W.ball_sub hs)

theorem ofCoord_mem_qball {s : Fin D.m → ℂ} (hs : s ∈ ball D.s₀ W.ε) :
    D.cS.ofCoord s ∈ W.qball := by
  refine ⟨D.cS.ofCoord_mem_source (W.ball_sub hs), ?_⟩
  change D.cS.toCoord (D.cS.ofCoord s) ∈ ball D.s₀ W.ε
  rw [W.toCoord_ofCoord hs]
  exact hs

/-! ### The fibre groups in adapted coordinates -/

theorem crd_Pt {s : Fin D.m → ℂ} (hs : s ∈ ball D.s₀ W.ε) {a : D.K} (ha : ‖a‖ ≤ W.r) :
    D.crd (D.Pt (s, a)) = (s, a) := by
  obtain ⟨h1, h2⟩ := W.mem_target s hs a ha
  change D.sub.chart (D.cA.toCoord (D.cA.ofCoord (D.sub.chart.symm (s, a)))) = (s, a)
  rw [D.cA.toCoord_ofCoord h2, D.sub.chart.right_inv h1]

theorem continuousAt_Pt {s : Fin D.m → ℂ} (hs : s ∈ ball D.s₀ W.ε) {a : D.K}
    (ha : ‖a‖ ≤ W.r) : ContinuousAt D.Pt (s, a) := by
  obtain ⟨h1, h2⟩ := W.mem_target s hs a ha
  exact ContinuousAt.comp (g := D.cA.ofCoord) (f := D.sub.chart.symm)
    (D.cA.continuousAt_ofCoord h2) (D.sub.chart.continuousAt_symm h1)

theorem pt_law' {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {a b : D.K} (ha : ‖a‖ ≤ W.r)
    (hb : ‖b‖ ≤ W.r) : D.pt q (D.law (D.cS.toCoord q) a b) = D.pt q a + D.pt q b := by
  have h := W.pt_law _ hq.2 a b ha hb
  rwa [W.ofCoord_toCoord hq] at h

theorem fiberPoint_pt {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {a : D.K} (ha : ‖a‖ ≤ W.r) :
    complexAbelianFiberPoint A q (D.pt q a) = D.Pt (D.cS.toCoord q, a) := by
  have h := W.fpt_eq _ hq.2 a ha
  change complexAbelianFiberPoint A (D.cS.ofCoord (D.cS.toCoord q))
    (D.pt (D.cS.ofCoord (D.cS.toCoord q)) a) = _ at h
  rwa [W.ofCoord_toCoord hq] at h

theorem zeroSec_eq_Pt {q : RationalPoint ℂ S} (hq : q ∈ W.qball) :
    q ≫ zeroSec A = D.Pt (D.cS.toCoord q, 0) := by
  rw [W.Pt_zero _ hq.2, W.ofCoord_toCoord hq]

theorem pt_zero {q : RationalPoint ℂ S} (hq : q ∈ W.qball) : D.pt q 0 = 0 := by
  change toFiber A q (D.Pt (D.cS.toCoord q, 0)) = 0
  rw [← W.zeroSec_eq_Pt hq]
  exact toFiber_proj_zeroSec A q

theorem pt_injective {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {a b : D.K} (ha : ‖a‖ ≤ W.r)
    (hb : ‖b‖ ≤ W.r) (h : D.pt q a = D.pt q b) : a = b := by
  have h1 := congrArg (complexAbelianFiberPoint A q) h
  rw [W.fiberPoint_pt hq ha, W.fiberPoint_pt hq hb] at h1
  have h2 := congrArg D.crd h1
  rw [W.crd_Pt hq.2 ha, W.crd_Pt hq.2 hb] at h2
  exact congrArg Prod.snd h2

/-! ### The exponential -/

theorem pt_localExp_nsmul {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {w : D.K}
    (hw : ‖w‖ ≤ W.r / 16) (k : ℕ) (hk : (k : ℝ) * ‖w‖ ≤ W.r / 16) :
    D.pt q (localExp D.law (D.cS.toCoord q) ((k : ℂ) • w)) =
      k • D.pt q (localExp D.law (D.cS.toCoord q) w) := by
  have hr := W.uniform.r_pos
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_smul, W.uniform.localExp_zero hq.2, zero_smul, W.pt_zero hq]
  | succ k ih =>
    have hk' : (k : ℝ) * ‖w‖ ≤ W.r / 16 :=
      le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (norm_nonneg w)) hk
    have e : ((k + 1 : ℕ) : ℂ) • w = (k : ℂ) • w + w := by
      push_cast
      rw [add_smul, one_smul]
    have hkw : ‖(k : ℂ) • w‖ ≤ W.r / 16 := by rw [norm_natCast_smul]; exact hk'
    have h1 : ‖localExp D.law (D.cS.toCoord q) ((k : ℂ) • w)‖ ≤ W.r :=
      (W.uniform.norm_localExp_le hq.2 (by linarith)).trans (by linarith)
    have h2 : ‖localExp D.law (D.cS.toCoord q) w‖ ≤ W.r :=
      (W.uniform.norm_localExp_le hq.2 (by linarith)).trans (by linarith)
    rw [e, W.uniform.localExp_add hq.2 (by linarith) (by linarith), W.pt_law' hq h1 h2,
      ih hk', succ_nsmul]

theorem expN_mul {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {v : D.K} (hv : ‖v‖ ≤ N * (W.r / 16)) :
    D.expN q N v = D.expN q (N * M) v := by
  have hr := W.uniform.r_pos
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hMr : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hMw : (M : ℂ) • (((N * M : ℕ) : ℂ)⁻¹ • v) = (N : ℂ)⁻¹ • v := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp
  have hvN : ‖v‖ / N ≤ W.r / 16 := by rw [div_le_iff₀ hNr]; linarith
  have hnw : ‖((N * M : ℕ) : ℂ)⁻¹ • v‖ = ‖v‖ / N / M := by
    rw [norm_natCast_inv_smul]
    push_cast
    rw [div_div]
  have hw : ‖((N * M : ℕ) : ℂ)⁻¹ • v‖ ≤ W.r / 16 := by
    rw [hnw]
    exact (div_le_self (by positivity) hMr).trans hvN
  have hkw : (M : ℝ) * ‖((N * M : ℕ) : ℂ)⁻¹ • v‖ ≤ W.r / 16 := by
    rw [hnw, mul_div_cancel₀ _ (by positivity)]
    exact hvN
  have key : D.pt q (localExp D.law (D.cS.toCoord q) ((N : ℂ)⁻¹ • v)) =
      M • D.pt q (localExp D.law (D.cS.toCoord q) (((N * M : ℕ) : ℂ)⁻¹ • v)) := by
    rw [← hMw]
    exact W.pt_localExp_nsmul hq hw M hkw
  unfold ChartData.expN
  rw [key, ← mul_nsmul']

/-- The exponential of the fibre over `q`: the local exponential, extended by multiplication. -/
def exp (q : RationalPoint ℂ S) (v : D.K) : ComplexPoints (complexAbelianFiber A q) :=
  D.expN q (⌈‖v‖ / (W.r / 16)⌉₊ + 1) v

theorem exp_eq_expN {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {N : ℕ} (hN : 0 < N)
    {v : D.K} (hv : ‖v‖ ≤ N * (W.r / 16)) : W.exp q v = D.expN q N v := by
  have hr := W.uniform.r_pos
  have h₀ : ‖v‖ ≤ ((⌈‖v‖ / (W.r / 16)⌉₊ + 1 : ℕ) : ℝ) * (W.r / 16) := by
    have h1 : ‖v‖ / (W.r / 16) ≤ ⌈‖v‖ / (W.r / 16)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (⌈‖v‖ / (W.r / 16)⌉₊ : ℝ) * (W.r / 16) ≤
        ((⌈‖v‖ / (W.r / 16)⌉₊ + 1 : ℕ) : ℝ) * (W.r / 16) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
    linarith
  unfold exp
  rw [W.expN_mul hq (Nat.succ_pos _) hN h₀, W.expN_mul hq hN (Nat.succ_pos _) hv, mul_comm]

theorem exp_small {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {v : D.K} (hv : ‖v‖ ≤ W.r / 16) :
    W.exp q v = D.pt q (localExp D.law (D.cS.toCoord q) v) := by
  rw [W.exp_eq_expN hq one_pos (by rw [Nat.cast_one, one_mul]; exact hv)]
  unfold ChartData.expN
  rw [Nat.cast_one, inv_one, one_smul, one_smul]

theorem exp_zero {q : RationalPoint ℂ S} (hq : q ∈ W.qball) : W.exp q 0 = 0 := by
  rw [W.exp_small hq (by rw [norm_zero]; linarith [W.uniform.r_pos]),
    W.uniform.localExp_zero hq.2, W.pt_zero hq]

theorem exp_add {q : RationalPoint ℂ S} (hq : q ∈ W.qball) (v w : D.K) :
    W.exp q (v + w) = W.exp q v + W.exp q w := by
  have hr := W.uniform.r_pos
  obtain ⟨N, hN, hb⟩ := exists_nat_bound (x := ‖v‖ + ‖w‖) (c := W.r / 16) (by positivity)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hv : ‖v‖ ≤ N * (W.r / 16) := by linarith [norm_nonneg w]
  have hw : ‖w‖ ≤ N * (W.r / 16) := by linarith [norm_nonneg v]
  have hvw : ‖v + w‖ ≤ N * (W.r / 16) := (norm_add_le v w).trans hb
  have hv' : ‖(N : ℂ)⁻¹ • v‖ ≤ W.r / 16 := by
    rw [norm_natCast_inv_smul, div_le_iff₀ hNr]; linarith
  have hw' : ‖(N : ℂ)⁻¹ • w‖ ≤ W.r / 16 := by
    rw [norm_natCast_inv_smul, div_le_iff₀ hNr]; linarith
  have h1 : ‖localExp D.law (D.cS.toCoord q) ((N : ℂ)⁻¹ • v)‖ ≤ W.r :=
    (W.uniform.norm_localExp_le hq.2 (by linarith)).trans (by linarith)
  have h2 : ‖localExp D.law (D.cS.toCoord q) ((N : ℂ)⁻¹ • w)‖ ≤ W.r :=
    (W.uniform.norm_localExp_le hq.2 (by linarith)).trans (by linarith)
  rw [W.exp_eq_expN hq hN hv, W.exp_eq_expN hq hN hw, W.exp_eq_expN hq hN hvw]
  unfold ChartData.expN
  rw [smul_add, W.uniform.localExp_add hq.2 (by linarith) (by linarith), W.pt_law' hq h1 h2,
    nsmul_add]

/-- The exponential of the fibre over a point of the base neighbourhood, as a homomorphism. -/
def expHom {q : RationalPoint ℂ S} (hq : q ∈ W.qball) :
    D.K →+ ComplexPoints (complexAbelianFiber A q) :=
  AddMonoidHom.mk' (W.exp q) (W.exp_add hq)

@[simp] theorem expHom_apply {q : RationalPoint ℂ S} (hq : q ∈ W.qball) (v : D.K) :
    W.expHom hq v = W.exp q v := rfl

theorem exp_injOn {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {v w : D.K} (hv : ‖v‖ ≤ W.r / 16)
    (hw : ‖w‖ ≤ W.r / 16) (h : W.exp q v = W.exp q w) : v = w := by
  have hr := W.uniform.r_pos
  rw [W.exp_small hq hv, W.exp_small hq hw] at h
  have h' := W.pt_injective hq
    ((W.uniform.norm_localExp_le hq.2 (by linarith)).trans (by linarith))
    ((W.uniform.norm_localExp_le hq.2 (by linarith)).trans (by linarith)) h
  exact W.uniform.injOn_localExp hq.2 (mem_closedBall_zero_iff.2 hv)
    (mem_closedBall_zero_iff.2 hw) h'

theorem exp_eq_zero_of_small {q : RationalPoint ℂ S} (hq : q ∈ W.qball) {v : D.K}
    (hv : ‖v‖ ≤ W.r / 16) (h : W.exp q v = 0) : v = 0 := by
  refine W.exp_injOn hq hv (by rw [norm_zero]; linarith [W.uniform.r_pos]) ?_
  rw [h, W.exp_zero hq]

theorem continuousAt_exp {q₁ : RationalPoint ℂ S} (hq₁ : q₁ ∈ W.qball) (v₁ : D.K) :
    ContinuousAt (fun x : RationalPoint ℂ S × D.K =>
      complexAbelianFiberPoint A x.1 (W.exp x.1 x.2)) (q₁, v₁) := by
  have hr := W.uniform.r_pos
  obtain ⟨N, hN, hb⟩ := exists_nat_bound (x := ‖v₁‖ + 1) (c := W.r / 16) (by positivity)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hw₁ : ‖(N : ℂ)⁻¹ • v₁‖ ≤ W.r / 16 := by
    rw [norm_natCast_inv_smul, div_le_iff₀ hNr]; linarith
  let g : RationalPoint ℂ S × D.K → RationalPoint ℂ (complexAbelianTotal A) := fun x =>
    D.Pt (D.cS.toCoord x.1, localExp D.law (D.cS.toCoord x.1) ((N : ℂ)⁻¹ • x.2)) ≫
      nsmulTot A N
  have hs : ContinuousAt (fun x : RationalPoint ℂ S × D.K => D.cS.toCoord x.1) (q₁, v₁) :=
    ContinuousAt.comp (g := D.cS.toCoord) (f := Prod.fst)
      (D.cS.continuousAt_toCoord hq₁.1) continuousAt_fst
  have hw : ContinuousAt (fun x : RationalPoint ℂ S × D.K => (N : ℂ)⁻¹ • x.2) (q₁, v₁) :=
    by fun_prop
  have he : ContinuousAt (fun z : (Fin D.m → ℂ) × D.K => localExp D.law z.1 z.2)
      (D.cS.toCoord q₁, (N : ℂ)⁻¹ • v₁) :=
    W.uniform.continuousOn_localExp.continuousAt (prod_mem_nhds (isOpen_ball.mem_nhds hq₁.2)
      (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by linarith))))
  have hpair : ContinuousAt (fun x : RationalPoint ℂ S × D.K =>
      (D.cS.toCoord x.1, localExp D.law (D.cS.toCoord x.1) ((N : ℂ)⁻¹ • x.2))) (q₁, v₁) :=
    hs.prodMk (ContinuousAt.comp (g := fun z : (Fin D.m → ℂ) × D.K => localExp D.law z.1 z.2)
      (f := fun x : RationalPoint ℂ S × D.K => (D.cS.toCoord x.1, (N : ℂ)⁻¹ • x.2))
      he (hs.prodMk hw))
  have hlexp : ‖localExp D.law (D.cS.toCoord q₁) ((N : ℂ)⁻¹ • v₁)‖ ≤ W.r :=
    (W.uniform.norm_localExp_le hq₁.2 (by linarith)).trans (by linarith)
  have hPt : ContinuousAt D.Pt
      (D.cS.toCoord q₁, localExp D.law (D.cS.toCoord q₁) ((N : ℂ)⁻¹ • v₁)) :=
    W.continuousAt_Pt hq₁.2 hlexp
  have hg : ContinuousAt g (q₁, v₁) :=
    ContinuousAt.comp (g := fun y : RationalPoint ℂ (complexAbelianTotal A) => y ≫ nsmulTot A N)
      (continuous_rationalSchemePointMap ℂ (nsmulTot A N)).continuousAt
      (ContinuousAt.comp (g := D.Pt) hPt hpair)
  refine hg.congr ?_
  have h1 : ∀ᶠ x : RationalPoint ℂ S × D.K in 𝓝 (q₁, v₁), x.1 ∈ W.qball :=
    continuousAt_fst.preimage_mem_nhds (W.isOpen_qball.mem_nhds hq₁)
  have h2 : ∀ᶠ x : RationalPoint ℂ S × D.K in 𝓝 (q₁, v₁), x.2 ∈ ball v₁ 1 :=
    continuousAt_snd.preimage_mem_nhds (ball_mem_nhds v₁ one_pos)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [mem_ball, dist_eq_norm] at hx2
  have hxN : ‖x.2‖ ≤ N * (W.r / 16) := by
    have := norm_sub_norm_le x.2 v₁
    linarith
  have hxw : ‖(N : ℂ)⁻¹ • x.2‖ ≤ W.r / 16 := by
    rw [norm_natCast_inv_smul, div_le_iff₀ hNr]; linarith
  have hlx : ‖localExp D.law (D.cS.toCoord x.1) ((N : ℂ)⁻¹ • x.2)‖ ≤ W.r :=
    (W.uniform.norm_localExp_le hx1.2 (by linarith)).trans (by linarith)
  change g x = complexAbelianFiberPoint A x.1 (W.exp x.1 x.2)
  rw [W.exp_eq_expN hx1 hN hxN]
  unfold ChartData.expN
  rw [fiberPoint_nsmul, W.fiberPoint_pt hx1 hlx]

/-! ### The local logarithm on the total space -/

/-- Points of the total space whose adapted coordinates lie in the window. -/
def tball : Set (RationalPoint ℂ (complexAbelianTotal A)) :=
  (D.cA.source ∩ D.cA.toCoord ⁻¹' D.sub.chart.source) ∩
    D.crd ⁻¹' (ball D.s₀ W.ε ×ˢ ball (0 : D.K) (15 * W.r / 256))

theorem isOpen_tball : IsOpen W.tball :=
  D.continuousOn_crd.isOpen_inter_preimage
    (D.cA.continuousOn_toCoord.isOpen_inter_preimage D.cA.isOpen_source D.sub.chart.open_source)
    (isOpen_ball.prod isOpen_ball)

/-- The logarithm of a point of the total space near the zero section. -/
def lg (z : RationalPoint ℂ (complexAbelianTotal A)) : D.K :=
  localLog D.law W.r (D.crd z).1 (D.crd z).2

theorem continuousOn_lg : ContinuousOn W.lg W.tball := by
  refine W.uniform.continuousOn_localLog.comp (D.continuousOn_crd.mono inter_subset_left) ?_
  intro z hz
  exact ⟨hz.2.1, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz.2.2).le⟩

theorem exp_lg {q : RationalPoint ℂ S} (hq : q ∈ W.qball)
    {z : RationalPoint ℂ (complexAbelianTotal A)} (hz : z ∈ W.tball) (hzq : z ≫ proj A = q) :
    ‖W.lg z‖ ≤ W.r / 16 ∧ W.exp q (W.lg z) = toFiber A q z := by
  have hfst : (D.crd z).1 = D.cS.toCoord q := by rw [D.crd_fst hz.1.1, hzq]
  have ha : ‖(D.crd z).2‖ ≤ 15 * W.r / 256 := (mem_ball_zero_iff.1 hz.2.2).le
  obtain ⟨h1, h2⟩ := W.uniform.localLog_mem hz.2.1 ha
  refine ⟨h1, ?_⟩
  change W.exp q (localLog D.law W.r (D.crd z).1 (D.crd z).2) = _
  rw [W.exp_small hq h1, ← hfst, h2]
  change toFiber A q (D.Pt (D.cS.toCoord q, (D.crd z).2)) = _
  rw [← hfst, Prod.mk.eta, D.Pt_crd hz.1]

theorem zeroSec_mem_tball {q : RationalPoint ℂ S} (hq : q ∈ W.qball) :
    q ≫ zeroSec A ∈ W.tball := by
  have hr := W.uniform.r_pos
  obtain ⟨h1, h2⟩ := W.mem_target _ hq.2 (0 : D.K) (by rw [norm_zero]; exact hr.le)
  rw [W.zeroSec_eq_Pt hq]
  refine ⟨⟨D.cA.ofCoord_mem_source h2, ?_⟩, ?_⟩
  · change D.cA.toCoord (D.cA.ofCoord (D.sub.chart.symm _)) ∈ D.sub.chart.source
    rw [D.cA.toCoord_ofCoord h2]
    exact D.sub.chart.map_target h1
  · change D.crd (D.Pt (D.cS.toCoord q, 0)) ∈ ball D.s₀ W.ε ×ˢ ball (0 : D.K) (15 * W.r / 256)
    rw [W.crd_Pt hq.2 (by rw [norm_zero]; exact hr.le)]
    exact Set.mk_mem_prod hq.2 (mem_ball_self (by positivity))

theorem lg_zeroSec {q : RationalPoint ℂ S} (hq : q ∈ W.qball) : W.lg (q ≫ zeroSec A) = 0 := by
  have hr := W.uniform.r_pos
  unfold lg
  rw [W.zeroSec_eq_Pt hq, W.crd_Pt hq.2 (by rw [norm_zero]; exact hr.le)]
  have := W.uniform.localLog_localExp hq.2 (v := 0) (by rw [norm_zero]; positivity)
  rw [W.uniform.localExp_zero hq.2] at this
  exact this

end Window

end ChartData

end Langlands.AbelianScheme.ComplexFamily
