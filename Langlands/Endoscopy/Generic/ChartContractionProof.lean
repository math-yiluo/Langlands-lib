import Langlands.Endoscopy.Generic.ChartContraction

/-! # Growth and contraction in a cocharacter chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter Tempered
open scoped Pointwise _root_.Topology
universe g
namespace ChartContraction

variable {F : Type} [NontriviallyNormedField F]
  {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {e : OpenPartialHomeomorph E G} {a : Fˣ →* G} {d : Fˣ → E →L[F] E}
  {U Q : Subgroup G} {q : E →L[F] E} {L : AddSubgroup E} {s : Fˣ}
  {C δ A : ℝ} {K : ℕ → OpenSubgroup G}

private def Local (e : OpenPartialHomeomorph E G) (a : Fˣ →* G)
    (U Q : Subgroup G) (q : E →L[F] E) (y : E) : Prop :=
  y ∈ e.source ∧ ∀ t : Fˣ,
    (a t * e y * (a t)⁻¹ ∈ U ↔ q y = y) ∧ (a t * e y * (a t)⁻¹ ∈ Q ↔ q y = 0)

private def Level (e : OpenPartialHomeomorph E G) (a : Fˣ →* G)
    (L : AddSubgroup E) (s : Fˣ) (K : ℕ → OpenSubgroup G) (n : ℕ) : Prop :=
  ∀ g : G, a (s ^ n) * g * (a (s ^ n))⁻¹ ∈ K n ↔
    g ∈ e '' (scaledSubgroup L (s ^ n) : Set E)

omit [IsTopologicalGroup G] in
private theorem Level.rep {n : ℕ} (h : Level e a L s K n) {g : G} (hg : g ∈ K n) :
    ∃ y ∈ scaledSubgroup L (s ^ n), g = a (s ^ n) * e y * (a (s ^ n))⁻¹ := by
  obtain ⟨y, hy, he⟩ := (h ((a (s ^ n))⁻¹ * g * a (s ^ n))).mp (by convert hg using 1; group)
  exact ⟨y, hy, by rw [he]; group⟩

omit [IsTopologicalGroup G] in
private theorem Level.mem {n : ℕ} (h : Level e a L s K n) {g : G} {y : E}
    (hy : y ∈ scaledSubgroup L (s ^ n)) (hg : g = a (s ^ n) * e y * (a (s ^ n))⁻¹) :
    g ∈ K n := by
  rw [hg]
  exact (h _).mpr ⟨y, hy, rfl⟩

private theorem bounds (ho : IsOpen (L : Set E)) (hc : IsCompact (L : Set E)) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧
      (∀ (t : Fˣ) y, ‖y‖ ≤ δ * ‖(t : F)‖ → y ∈ scaledSubgroup L t) ∧
      ∀ (t : Fˣ) y, y ∈ scaledSubgroup L t → ‖y‖ ≤ A * ‖(t : F)‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds L.zero_mem)
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have hnorm (t : Fˣ) (y : E) : ‖t⁻¹ • y‖ = ‖y‖ / ‖(t : F)‖ := by
    rw [Units.smul_def, norm_smul, Units.val_inv_eq_inv_val, norm_inv, div_eq_inv_mul]
  refine ⟨δ, max A 1, hδ, zero_lt_one.trans_le (le_max_right _ _), ?_, ?_⟩
  · intro t y hy
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    exact (div_le_iff₀ (norm_pos_iff.mpr t.ne_zero)).mpr hy
  · intro t y hy
    have h := hA (t⁻¹ • y) hy
    rw [hnorm] at h
    exact (div_le_iff₀ (norm_pos_iff.mpr t.ne_zero)).mp (h.trans (le_max_left _ _))

omit [NormedSpace F E] in
private theorem small (ht : Tendsto (fun n : ℕ => ((s ^ n : Fˣ) : F)) atTop (𝓝 0))
    (r : ℝ) {P : E → Prop} (hp : ∀ᶠ y in 𝓝 (0 : E), P y) :
    ∀ᶠ n : ℕ in atTop, ∀ y, ‖y‖ ≤ r * ‖((s ^ n : Fˣ) : F)‖ → P y := by
  obtain ⟨ε, hε, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  have h := ht.norm.const_mul r
  rw [norm_zero, mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn y hy
  apply he
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy.trans (le_of_lt hn)

private theorem norm_pow_le (hs : ‖(s : F)‖ < 1) (n : ℕ) : ‖((s ^ n : Fˣ) : F)‖ ≤ 1 := by
  rw [Units.val_pow_eq_pow_val, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hs.le

omit [IsTopologicalGroup G] in
private theorem exhaust (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1)
    (hm : ∀ (t : Fˣ) y, y ∈ e.source → d t y ∈ e.source → e (d t y) = a t * e y * (a t)⁻¹)
    (hl : ∀ᶠ y in 𝓝 (0 : E), Local e a U Q q y)
    (hu : ∀ t : Fˣ, ‖(t : F)‖ ≤ 1 → ∀ y, q y = y → ‖d t⁻¹ y‖ ≤ ‖(t : F)‖ ^ 2 * (C * ‖y‖))
    (hs : ‖(s : F)‖ < 1) (ht : Tendsto (fun n : ℕ => ((s ^ n : Fˣ) : F)) atTop (𝓝 0))
    (hδ : 0 < δ) (hi : ∀ (t : Fˣ) y, ‖y‖ ≤ δ * ‖(t : F)‖ → y ∈ scaledSubgroup L t)
    (hsrc : ∀ᶠ n : ℕ in atTop, ∀ y ∈ scaledSubgroup L (s ^ n), Local e a U Q q y)
    (hK : ∀ᶠ n in atTop, Level e a L s K n)
    (u : U) (hc : Tendsto (fun n : ℕ => (a (s ^ n))⁻¹ * u.val * a (s ^ n)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, u.val ∈ K n := by
  let f (n : ℕ) := (a (s ^ n))⁻¹ * u.val * a (s ^ n)
  have hf : Tendsto f atTop (𝓝 (e 0)) := by rw [h₁]; exact hc
  have hlog := (e.continuousAt_symm (e.map_source h₀)).tendsto.comp hf
  rw [e.left_inv h₀] at hlog
  obtain ⟨j, hj, hj'⟩ := ((hf.eventually (e.open_target.mem_nhds (e.map_source h₀))).and
    (hlog.eventually hl)).exists
  let y := e.symm (f j)
  have hy : Local e a U Q q y := hj'
  have he : u.val = a (s ^ j) * e y * (a (s ^ j))⁻¹ := by
    unfold y
    rw [e.right_inv hj]
    unfold f
    group
  have hq := ((hy.2 (s ^ j)).1).mp (he ▸ u.property)
  have hpos : 0 < δ * ‖((s ^ j : Fˣ) : F)‖ := mul_pos hδ (norm_pos_iff.mpr (s ^ j).ne_zero)
  have hlim := ht.norm.mul_const (C * ‖y‖)
  rw [norm_zero, zero_mul] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  filter_upwards [hK, hsrc, eventually_ge_atTop (j + N)] with n hn hn' hnj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
  have hz : d (s ^ k)⁻¹ y ∈ scaledSubgroup L (s ^ (j+k)) := by
    apply hi
    refine (hu _ (norm_pow_le hs k) y hq).trans ?_
    have hk : ‖((s ^ k : Fˣ) : F)‖ * (C * ‖y‖) ≤ δ * ‖((s ^ j : Fˣ) : F)‖ :=
      le_of_lt (hN k (by omega))
    rw [pow_add, Units.val_mul, norm_mul, sq, mul_assoc, ← mul_assoc δ,
      mul_comm _ ‖((s ^ k : Fˣ) : F)‖]
    exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
  apply hn.mem hz
  rw [hm _ _ hy.1 (hn' _ hz).1, map_inv, pow_add, map_mul, he]
  group

omit [IsTopologicalGroup G] in
private theorem cofinal (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1) (hC : 0 < C)
    (hm : ∀ (t : Fˣ) y, y ∈ e.source → d t y ∈ e.source → e (d t y) = a t * e y * (a t)⁻¹)
    (hp : ∀ t : Fˣ, ‖(t : F)‖ ≤ 1 → ∀ y, q y = 0 → ‖d t y‖ ≤ C * ‖y‖)
    (hs : ‖(s : F)‖ < 1) (ht : Tendsto (fun n : ℕ => ((s ^ n : Fˣ) : F)) atTop (𝓝 0))
    (ho : ∀ (t : Fˣ) y, y ∈ scaledSubgroup L t → ‖y‖ ≤ A * ‖(t : F)‖)
    (hsrc : ∀ᶠ n : ℕ in atTop, ∀ y ∈ scaledSubgroup L (s ^ n), Local e a U Q q y)
    (hK : ∀ᶠ n in atTop, Level e a L s K n) (J : OpenSubgroup G) :
    ∀ᶠ n in atTop, ∀ p : Q, p.val ∈ K n → p.val ∈ J := by
  have hj : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.source ∧ e y ∈ J := by
    apply (e.open_source.eventually_mem h₀).and
    exact (e.continuousAt h₀).tendsto.eventually (J.isOpen.eventually_mem (by rw [h₁]; exact J.one_mem))
  filter_upwards [hK, hsrc, small ht (C * A) hj] with n hn hlocal hJ p hpn
  obtain ⟨y, hy, he⟩ := hn.rep hpn
  have hq := (((hlocal _ hy).2 _).2).mp (he ▸ p.property)
  have hz := hJ (d (s ^ n) y) (by
    rw [mul_assoc]
    exact (hp _ (norm_pow_le hs n) _ hq).trans (mul_le_mul_of_nonneg_left (ho _ _ hy) hC.le))
  rw [he, ← hm _ _ (hlocal y hy).1 hz.1]
  exact hz.2

omit [IsTopologicalGroup G] in
private theorem change_level (hm : ∀ (t : Fˣ) y, y ∈ e.source → d t y ∈ e.source →
      e (d t y) = a t * e y * (a t)⁻¹)
    {y : E} {v : G} {t r : Fˣ} (hy : y ∈ e.source) (hz : d r y ∈ e.source)
    (he : v = a (t*r) * e y * (a (t*r))⁻¹) : v = a t * e (d r y) * (a t)⁻¹ := by
  rw [he, map_mul, hm r y hy hz]
  group

private theorem return_set (d : Fˣ → E →L[F] E) {n : ℕ} {y : E}
    (hy : y ∈ scaledSubgroup L (s ^ (n+1))) :
    d s y ∈ (s ^ n) • (d s '' (s • (L : Set E))) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨(s ^ n)⁻¹ • y, ?_, by simp only [Units.smul_def, map_smul]⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_smul, ← mul_inv_rev, ← pow_succ]
  exact hy

end ChartContraction

open ChartContraction in
set_option maxHeartbeats 900000 in
theorem chartContraction : ChartContractionStatement.{g} := by
  intro F _ E _ _ G _ _ _ e a d U Q q L C h₀ h₁ hlo hlc hC hm hdir hb hcon
  obtain ⟨δ,A,hδ,hA,hi,ho⟩ := bounds (F := F) hlo hlc
  have hca := mul_pos hC hA
  obtain ⟨x, hx, hsmall⟩ := NormedField.exists_norm_lt F (lt_min zero_lt_one (div_pos hδ hca))
  let s := Units.mk0 x (norm_pos_iff.mp hx)
  have hs : ‖(s : F)‖ < 1 := (lt_min_iff.mp hsmall).1
  have hsA : ‖(s : F)‖ * (C * A) ≤ δ := ((lt_div_iff₀ hca).mp (lt_min_iff.mp hsmall).2).le
  have ht : Tendsto (fun n : ℕ => ((s ^ n : Fˣ) : F)) atTop (𝓝 0) := by
    simp only [Units.val_pow_eq_pow_val]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs
  let S := d s '' (s • (L : Set E))
  refine ⟨s, S, hs, (hlc.smul s).image (d s).continuous, ht, ?_⟩
  intro K hK
  change ∀ᶠ n in atTop, Level e a L s K n at hK
  have hl : ∀ᶠ y in 𝓝 (0 : E), Local e a U Q q y := (e.open_source.eventually_mem h₀).and hdir
  have hL : ∀ᶠ n : ℕ in atTop, ∀ y ∈ scaledSubgroup L (s ^ n), Local e a U Q q y :=
    (small ht A hl).mono fun n hn y hy => hn y (ho _ _ hy)
  refine ⟨fun u => exhaust h₀ h₁ hm hl (fun t h y => (hb t h y).1) hs ht hδ hi hL hK u
    (hcon s hs u), cofinal h₀ h₁ hC hm (fun t h y => (hb t h y).2) hs ht ho hL hK, ?_⟩
  have hS : ∀ᶠ n : ℕ in atTop, ∀ y ∈ scaledSubgroup L (s ^ (n+1)), Local e a U Q q (d s y) := by
    filter_upwards [small ht (‖d s‖ * A * ‖(s : F)‖) hl] with n hn y hy
    apply hn
    apply (d s).le_opNorm y |>.trans
    have h := mul_le_mul_of_nonneg_left (ho _ _ hy) (norm_nonneg (d s))
    rw [pow_succ, Units.val_mul, norm_mul] at h
    exact h.trans_eq (by ring)
  filter_upwards [hL, hK, (tendsto_add_atTop_nat 1).eventually hL,
    (tendsto_add_atTop_nat 1).eventually hK, hS] with n hn hkn hn' hkn' hs'
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨y, hy, he⟩ := hkn.rep hu
    have hq := (((hn y hy).2 _).1).mp (he ▸ u.property)
    have hz : d s⁻¹ y ∈ scaledSubgroup L (s ^ (n+1)) := by
      apply hi
      calc
        _ ≤ ‖(s : F)‖ ^ 2 * (C * (A * ‖((s ^ n : Fˣ) : F)‖)) :=
          ((hb _ hs.le y).1 hq).trans (by gcongr; exact ho _ _ hy)
        _ = (‖(s : F)‖ * (C * A)) * ‖((s ^ (n+1) : Fˣ) : F)‖ := by
          rw [pow_succ s n, Units.val_mul, norm_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsA (norm_nonneg _)
    apply hkn'.mem hz
    apply change_level hm (hn y hy).1 (hn' _ hz).1
    rwa [pow_succ, mul_inv_cancel_right]
  · intro p hp
    obtain ⟨y, hy, he⟩ := hkn'.rep hp
    have hq := (((hn' y hy).2 _).2).mp (he ▸ p.property)
    have hz : d s y ∈ scaledSubgroup L (s ^ n) := by
      apply hi
      calc
        _ ≤ C * (A * ‖((s ^ (n+1) : Fˣ) : F)‖) :=
          ((hb _ hs.le y).2 hq).trans (mul_le_mul_of_nonneg_left (ho _ _ hy) hC.le)
        _ = (‖(s : F)‖ * (C * A)) * ‖((s ^ n : Fˣ) : F)‖ := by
          rw [pow_succ, Units.val_mul, norm_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsA (norm_nonneg _)
    apply hkn.mem hz
    exact change_level hm (hn' y hy).1 (hn _ hz).1 (by rwa [← pow_succ])
  · intro u hu
    obtain ⟨y, hy, he⟩ := hkn'.rep hu
    have hz := hs' y hy
    have he' : u.val = a (s ^ n) * e (d s y) * (a (s ^ n))⁻¹ :=
      change_level hm (hn' y hy).1 hz.1 (by rwa [← pow_succ])
    exact ⟨_, return_set d hy, (hz.2 _).1.mp (he' ▸ u.property), he'⟩

end Langlands.Endoscopy.Generic
