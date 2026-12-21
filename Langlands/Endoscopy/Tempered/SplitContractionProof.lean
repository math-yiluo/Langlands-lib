import Langlands.Endoscopy.Tempered.SplitContractionStatement
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Tempered.ExponentialSupportProof

/-! # Contraction in the two triangular directions -/

noncomputable section
open scoped Topology Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace Tempered
attribute [local instance] adjointAction

namespace Contraction

variable {F : Type} [NontriviallyNormedField F] {b : Family} {n : ℕ}
  {a : Fˣ →* points b n F}

private theorem bounds {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y]
    (L : AddSubgroup Y) (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y)) :
    ∃ δ A : ℝ, 0 < δ ∧ 1 ≤ A ∧
      (∀ (t : Fˣ) M, ‖M‖ ≤ δ * ‖(t : F)‖ → M ∈ scaledSubgroup L t) ∧
      ∀ (t : Fˣ) M, M ∈ scaledSubgroup L t → ‖M‖ ≤ A * ‖(t : F)‖ := by
  obtain ⟨δ, hδ, hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds L.zero_mem)
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have hnorm (t : Fˣ) (M : Y) : ‖t⁻¹ • M‖ = ‖M‖ / ‖(t : F)‖ := by
    rw [Units.smul_def, norm_smul, Units.val_inv_eq_inv_val, norm_inv, div_eq_inv_mul]
  refine ⟨δ, max A 1, hδ, le_max_right _ _, ?_, ?_⟩
  · intro t M h
    apply hi
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    exact (div_le_iff₀ (norm_pos_iff.mpr t.ne_zero)).mpr h
  · intro t M h
    have hm := hA (t⁻¹ • M) h
    rw [hnorm] at hm
    exact (div_le_iff₀ (norm_pos_iff.mpr t.ne_zero)).mp (hm.trans (le_max_left _ _))

private theorem up_entry (ha : PrincipalAction a) (t : Fˣ) (M : Mat b n F)
    (i j : Index b n) (hij : i ≤ j) :
    (((a t)⁻¹).val.val * M * (((a t)⁻¹).val⁻¹).val) i j =
      (t : F) ^ (2 * j.val - 2 * i.val) * M i j := by
  rw [← map_inv, (ha t⁻¹).2, inv_pow, inv_pow, inv_div_inv, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, div_eq_mul_inv,
    ← pow_sub₀ _ t.ne_zero (Nat.mul_le_mul_left 2 hij)]

private theorem upper (ha : PrincipalAction a) (t : Fˣ) (ht : ‖(t : F)‖ ≤ 1)
    (M : lieSpace b n F) (hm : ∀ i j, j ≤ i → M.val i j = 0) :
    ‖(a t)⁻¹ • M‖ ≤ ‖(t : F)‖ ^ 2 * ‖M‖ := by
  change ‖((a t)⁻¹).val.val * M.val * (((a t)⁻¹).val⁻¹).val‖ ≤ _
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rcases le_or_gt j i with h | h
  · rw [← map_inv, (ha t⁻¹).2, hm _ _ h, mul_zero, norm_zero]
    positivity
  rw [up_entry ha t _ i j h.le, norm_mul, norm_pow]
  have hx : i.val < j.val := h
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) ht (by omega))
    (Matrix.norm_entry_le_entrywise_sup_norm M.val) (norm_nonneg _) (sq_nonneg _)

private theorem lower (ha : PrincipalAction a) (t : Fˣ) (ht : ‖(t : F)‖ ≤ 1)
    (M : lieSpace b n F) (hm : ∀ i j, i < j → M.val i j = 0) :
    ‖a t • M‖ ≤ ‖M‖ := by
  change ‖(a t).val.val * M.val * ((a t).val⁻¹).val‖ ≤ _
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  rw [(ha t).2]
  rcases lt_or_ge i j with h | h
  · rw [hm _ _ h, mul_zero, norm_zero]; exact norm_nonneg _
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    div_eq_mul_inv, ← pow_sub₀ _ t.ne_zero (Nat.mul_le_mul_left 2 h), norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans
    (Matrix.norm_entry_le_entrywise_sup_norm M.val)

variable [IsUltrametricDist F]

private theorem forward_bound (g : points b n F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : lieSpace b n F, ‖g • M‖ ≤ B * ‖M‖ := by
  refine ⟨‖g.val.val‖ * ‖(g.val⁻¹).val‖, by positivity, fun M => ?_⟩
  change ‖g.val.val * M.val * (g.val⁻¹).val‖ ≤ _
  rw [mul_right_comm ‖g.val.val‖]
  exact (UltrametricMatrix.norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (UltrametricMatrix.norm_mul_le _ _) (norm_nonneg _))

variable [CompleteSpace F]

section

private local instance supRing : NormedRing (Mat b n F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Mat b n F)),
    (inferInstance : Ring (Mat b n F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supComplete : @CompleteSpace (Mat b n F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Index b n → Index b n → F))

private theorem contracts (ha : PrincipalAction a) {s : Fˣ}
    (ht : Tendsto (fun k : ℕ => ((s ^ k : Fˣ) : F)) atTop (𝓝 0)) (u : unipotent b n F) :
    Tendsto (fun k : ℕ => (a (s ^ k))⁻¹ * u.val * a (s ^ k)) atTop (𝓝 1) := by
  have hj : Topology.IsEmbedding (fun g : points b n F => g.val.val) :=
    Units.isOpenEmbedding_val.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  apply hj.tendsto_nhds_iff.mpr
  change Tendsto (fun k : ℕ => ((a (s ^ k))⁻¹).val.val * u.val.val.val * (a (s ^ k)).val.val)
    atTop (𝓝 (1 : Mat b n F))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he (t : Fˣ) : ((((a t)⁻¹).val.val * u.val.val.val * (a t).val.val)) i j =
      ((t⁻¹ ^ (2 * i.val) / t⁻¹ ^ (2 * j.val) : Fˣ) : F) * u.val.val.val i j := by
    simpa only [map_inv, Subgroup.coe_inv, inv_inv] using (ha t⁻¹).2 u.val.val.val i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Matrix.one_apply_ne h.ne]
    have hx : i.val < j.val := h
    have hp := (ht.pow (2 * j.val - 2 * i.val)).mul_const (u.val.val.val i j)
    rw [zero_pow (by omega), zero_mul] at hp
    refine hp.congr' (Eventually.of_forall fun k => ?_)
    simpa only [Subgroup.coe_inv, inv_inv] using
      (up_entry ha (s ^ k) u.val.val.val i j h.le).symm
  · have hu : u.val.val.val i i = 1 := u.property.2 i
    simpa only [he, div_self', Units.val_one, one_mul, hu, Matrix.one_apply_eq] using
      (tendsto_const_nhds (x := (1 : F)) (f := (atTop : Filter ℕ)))
  · have hu : u.val.val.val i j = 0 := u.property.1 h
    simp only [he, hu, mul_zero, Matrix.one_apply_ne h.ne']
    exact tendsto_const_nhds

end

variable {e : OpenPartialHomeomorph (lieSpace b n F) (points b n F)}
  {s : Fˣ} {L : AddSubgroup (lieSpace b n F)} {K : ℕ → OpenSubgroup (points b n F)}

private def Good (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F))
    (a : Fˣ →* points b n F) (M : lieSpace b n F) : Prop :=
  M ∈ e.source ∧ ∀ t : Fˣ,
    let z := a t * e M * (a t)⁻¹
    (z ∈ unipotent b n F ↔ ∀ i j, j ≤ i → M.val i j = 0) ∧
    (z ∈ oppositeBorel b n F ↔ ∀ i j, i < j → M.val i j = 0)

private def ImageAt (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F))
    (a : Fˣ →* points b n F) (L : AddSubgroup (lieSpace b n F)) (s : Fˣ)
    (K : ℕ → OpenSubgroup (points b n F)) (k : ℕ) : Prop :=
  ∀ g : points b n F, a (s ^ k) * g * (a (s ^ k))⁻¹ ∈ K k ↔
    g ∈ e '' (scaledSubgroup L (s ^ k) : Set (lieSpace b n F))

omit [IsUltrametricDist F] [CompleteSpace F] in
private theorem ImageAt.mem {k : ℕ} (h : ImageAt e a L s K k)
    {M : lieSpace b n F} (hm : M ∈ scaledSubgroup L (s ^ k)) :
    a (s ^ k) * e M * (a (s ^ k))⁻¹ ∈ K k := (h _).mpr ⟨M, hm, rfl⟩

omit [IsUltrametricDist F] [CompleteSpace F] in
private theorem ImageAt.rep {k : ℕ} (h : ImageAt e a L s K k) {g : points b n F}
    (hg : g ∈ K k) :
    ∃ M ∈ scaledSubgroup L (s ^ k), g = a (s ^ k) * e M * (a (s ^ k))⁻¹ := by
  obtain ⟨M, hm, he⟩ := (h ((a (s ^ k))⁻¹ * g * a (s ^ k))).mp (by simpa [mul_assoc] using hg)
  exact ⟨M, hm, by rw [he]; group⟩

omit [IsUltrametricDist F] [CompleteSpace F] in
private theorem small {Y : Type} [NormedAddCommGroup Y] {p : Y → Prop}
    (hp : ∀ᶠ x in 𝓝 (0 : Y), p x)
    (ht : Tendsto (fun k : ℕ => ((s ^ k : Fˣ) : F)) atTop (𝓝 0)) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ M : Y, ‖M‖ ≤ A * ‖((s ^ k : Fˣ) : F)‖ → p M := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  have ha := ht.norm.const_mul A
  rw [norm_zero, mul_zero] at ha
  filter_upwards [ha.eventually (gt_mem_nhds hδ)] with k hk
  intro M hm
  apply h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hm.trans (le_of_lt hk)

variable [CharZero F]

private theorem move (he : ∀ M ∈ e.source, (e M).val.val = exp M.val)
    (g : points b n F) {M : lieSpace b n F} (hM : M ∈ e.source) (h : g • M ∈ e.source) :
    e (g • M) = g * e M * g⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change (e (g • M)).val.val = g.val.val * (e M).val.val * (g.val⁻¹).val
  rw [he M hM, he _ h]
  exact (exponentialSupport F (size b n)).2.1 g.val M.val

private theorem exhaust (ha : PrincipalAction a) (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1)
    (he : ∀ M ∈ e.source, (e M).val.val = exp M.val)
    (hgood : ∀ᶠ M in 𝓝 0, Good e a M)
    (ht : Tendsto (fun k : ℕ => ((s ^ k : Fˣ) : F)) atTop (𝓝 0)) (hs : ‖(s : F)‖ < 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ (t : Fˣ) M, ‖M‖ ≤ δ * ‖(t : F)‖ → M ∈ scaledSubgroup L t)
    (hL : ∀ᶠ k : ℕ in atTop, ∀ M ∈ scaledSubgroup L (s ^ k), Good e a M)
    (hK : ∀ᶠ k in atTop, ImageAt e a L s K k) (u : unipotent b n F) :
    ∀ᶠ k in atTop, u.val ∈ K k := by
  let f (j : ℕ) := (a (s ^ j))⁻¹ * u.val * a (s ^ j)
  have hf : Tendsto f atTop (𝓝 (e 0)) := h₁.symm ▸ contracts ha ht u
  have hlog : Tendsto (fun j => e.symm (f j)) atTop (𝓝 0) := by
    have h := (e.continuousAt_symm (e.map_source h₀)).tendsto.comp hf
    rwa [e.left_inv h₀] at h
  -- Fix one logarithm in the chart. The inverse adjoint action contracts it at least
  -- twice as fast in the exponent as the lattice radius shrinks.
  obtain ⟨j, hj, hj'⟩ :=
    ((hf.eventually (e.open_target.mem_nhds (e.map_source h₀))).and
      (hlog.eventually hgood)).exists
  let M := e.symm (f j)
  have hm : Good e a M := hj'
  have hu : a (s ^ j) * e M * (a (s ^ j))⁻¹ = u.val := by
    unfold M
    rw [e.right_inv hj]
    unfold f
    group
  have hup := ((hm.2 (s ^ j)).1).mp (hu.symm ▸ u.property)
  have hpos : 0 < δ * ‖((s ^ j : Fˣ) : F)‖ := mul_pos hδ (norm_pos_iff.mpr (s ^ j).ne_zero)
  have hlim := ht.norm.mul_const ‖M‖
  rw [norm_zero, zero_mul] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  filter_upwards [hK, hL, eventually_ge_atTop (N + j)] with m hKm hLm hmj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ m by omega)
  let Y := (a (s ^ k))⁻¹ • M
  have hk : ‖((s ^ k : Fˣ) : F)‖ ≤ 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hs.le
  have hy : Y ∈ scaledSubgroup L (s ^ (j+k)) := by
    apply hi
    refine (upper ha (s ^ k) hk M hup).trans ?_
    have hnk : ‖((s ^ k : Fˣ) : F)‖ * ‖M‖ ≤ δ * ‖((s ^ j : Fˣ) : F)‖ :=
      le_of_lt (hN k (by omega))
    rw [pow_add, Units.val_mul, norm_mul, sq, mul_assoc, ← mul_assoc δ, mul_comm _ ‖((s ^ k : Fˣ) : F)‖]
    exact mul_le_mul_of_nonneg_left hnk (norm_nonneg _)
  have h := hKm.mem hy
  rw [show e Y = _ from move he (a (s ^ k))⁻¹ hm.1 (hLm Y hy).1,
    pow_add, map_mul, inv_inv] at h
  rw [← hu]
  convert h using 1
  group

private theorem cofinal (ha : PrincipalAction a) (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1)
    (he : ∀ M ∈ e.source, (e M).val.val = exp M.val)
    (ht : Tendsto (fun k : ℕ => ((s ^ k : Fˣ) : F)) atTop (𝓝 0)) (hs : ‖(s : F)‖ < 1)
    {A : ℝ} (ho : ∀ (t : Fˣ) M, M ∈ scaledSubgroup L t → ‖M‖ ≤ A * ‖(t : F)‖)
    (hL : ∀ᶠ k : ℕ in atTop, ∀ M ∈ scaledSubgroup L (s ^ k), Good e a M)
    (hK : ∀ᶠ k in atTop, ImageAt e a L s K k) (H : OpenSubgroup (points b n F)) :
    ∀ᶠ k in atTop, ∀ p : oppositeBorel b n F, p.val ∈ K k → p.val ∈ H := by
  have hnear : ∀ᶠ M in 𝓝 0, M ∈ e.source ∧ e M ∈ H :=
    (e.open_source.eventually_mem h₀).and
      ((e.continuousAt h₀).eventually (H.isOpen.eventually_mem (h₁.symm ▸ H.one_mem)))
  filter_upwards [hK, hL, small hnear ht A] with k hKk hLk hsmall
  intro p hp
  obtain ⟨M, hm, h⟩ := hKk.rep hp
  obtain ⟨hM, hd⟩ := hLk M hm
  have hl := ((hd (s ^ k)).2).mp (h ▸ p.property)
  have hk : ‖((s ^ k : Fˣ) : F)‖ ≤ 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hs.le
  obtain ⟨hy, hH⟩ := hsmall _ ((lower ha _ hk M hl).trans (ho _ M hm))
  rwa [h, ← move he _ hM hy]

private theorem next_upper (ha : PrincipalAction a)
    (he : ∀ M ∈ e.source, (e M).val.val = exp M.val)
    {δ A : ℝ} (hs : ‖(s : F)‖ < 1) (hsA : ‖(s : F)‖ * A ≤ δ)
    (hi : ∀ (t : Fˣ) M, ‖M‖ ≤ δ * ‖(t : F)‖ → M ∈ scaledSubgroup L t)
    (ho : ∀ (t : Fˣ) M, M ∈ scaledSubgroup L t → ‖M‖ ≤ A * ‖(t : F)‖)
    {k : ℕ} (hL : ∀ M ∈ scaledSubgroup L (s ^ k), Good e a M)
    (hL' : ∀ M ∈ scaledSubgroup L (s ^ (k+1)), Good e a M)
    (hK : ImageAt e a L s K k) (hK' : ImageAt e a L s K (k+1))
    (u : unipotent b n F) (hu : u.val ∈ K k) : u.val ∈ K (k+1) := by
  obtain ⟨M, hm, h⟩ := hK.rep hu
  obtain ⟨hM, hd⟩ := hL M hm
  have hup := ((hd (s ^ k)).1).mp (h ▸ u.property)
  have hy : (a s)⁻¹ • M ∈ scaledSubgroup L (s ^ (k+1)) := by
    apply hi
    refine (upper ha s hs.le M hup).trans ?_
    rw [pow_succ s k, Units.val_mul, norm_mul]
    calc
      _ ≤ ‖(s : F)‖ ^ 2 * (A * ‖((s ^ k : Fˣ) : F)‖) :=
        mul_le_mul_of_nonneg_left (ho _ M hm) (sq_nonneg _)
      _ = (‖(s : F)‖ * A) * (‖((s ^ k : Fˣ) : F)‖ * ‖(s : F)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsA (by positivity)
  have hm' := hK'.mem hy
  rw [move he _ hM (hL' _ hy).1, pow_succ, map_mul, inv_inv] at hm'
  rw [h]
  convert hm' using 1
  group

private theorem prev_lower (ha : PrincipalAction a)
    (he : ∀ M ∈ e.source, (e M).val.val = exp M.val)
    {δ A : ℝ} (hs : ‖(s : F)‖ < 1) (hsA : ‖(s : F)‖ * A ≤ δ)
    (hi : ∀ (t : Fˣ) M, ‖M‖ ≤ δ * ‖(t : F)‖ → M ∈ scaledSubgroup L t)
    (ho : ∀ (t : Fˣ) M, M ∈ scaledSubgroup L t → ‖M‖ ≤ A * ‖(t : F)‖)
    {k : ℕ} (hL : ∀ M ∈ scaledSubgroup L (s ^ k), Good e a M)
    (hL' : ∀ M ∈ scaledSubgroup L (s ^ (k+1)), Good e a M)
    (hK : ImageAt e a L s K k) (hK' : ImageAt e a L s K (k+1))
    (p : oppositeBorel b n F) (hp : p.val ∈ K (k+1)) : p.val ∈ K k := by
  obtain ⟨M, hm, h⟩ := hK'.rep hp
  obtain ⟨hM, hd⟩ := hL' M hm
  have hl := ((hd (s ^ (k+1))).2).mp (h ▸ p.property)
  have hy : a s • M ∈ scaledSubgroup L (s ^ k) := by
    apply hi
    refine ((lower ha s hs.le M hl).trans (ho _ M hm)).trans ?_
    rw [pow_succ, Units.val_mul, norm_mul, ← mul_assoc, mul_comm _ ‖(s : F)‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsA (norm_nonneg _)
  have hm' := hK.mem hy
  rw [move he _ hM (hL _ hy).1] at hm'
  rw [h, pow_succ, map_mul]
  convert hm' using 1
  group

private theorem next_ball (he : ∀ M ∈ e.source, (e M).val.val = exp M.val)
    {A B C : ℝ} (hA : 1 ≤ A) (hs : ‖(s : F)‖ < 1) (hB : 0 ≤ B) (hC : B * A ≤ C)
    (hb : ∀ M : lieSpace b n F, ‖a s • M‖ ≤ B * ‖M‖)
    (ho : ∀ (t : Fˣ) M, M ∈ scaledSubgroup L t → ‖M‖ ≤ A * ‖(t : F)‖)
    {k : ℕ} (hL' : ∀ M ∈ scaledSubgroup L (s ^ (k+1)), Good e a M)
    (hK' : ImageAt e a L s K (k+1))
    (hsmall : ∀ M : lieSpace b n F, ‖M‖ ≤ C * ‖((s ^ k : Fˣ) : F)‖ → Good e a M)
    (u : unipotent b n F) (hu : u.val ∈ K (k+1)) :
    ∃ M : lieSpace b n F, ‖M‖ ≤ C * ‖((s ^ k : Fˣ) : F)‖ ∧
      (∀ i j, j ≤ i → M.val i j = 0) ∧ u.val = a (s ^ k) * e M * (a (s ^ k))⁻¹ := by
  obtain ⟨M, hm, h⟩ := hK'.rep hu
  have hle : ‖a s • M‖ ≤ C * ‖((s ^ k : Fˣ) : F)‖ := by
    refine ((hb M).trans (mul_le_mul_of_nonneg_left (ho _ M hm) hB)).trans ?_
    rw [pow_succ, Units.val_mul, norm_mul, ← mul_assoc B]
    exact mul_le_mul hC (mul_le_of_le_one_right (norm_nonneg _) hs.le)
      (by positivity) ((mul_nonneg hB (zero_le_one.trans hA)).trans hC)
  have hv := hsmall _ hle
  have heq : u.val = a (s ^ k) * e (a s • M) * (a (s ^ k))⁻¹ := by
    rw [h, move he _ (hL' M hm).1 hv.1, pow_succ, map_mul]
    group
  exact ⟨_, hle, ((hv.2 (s ^ k)).1).mp (heq ▸ u.property), heq⟩

end Contraction

open Contraction in
/-- A single geometric sequence gives upper exhaustion and opposite cofinality,
eventual nesting in both directions and a common bound for the scaled lattices
and the next upper factor in the current coordinates. -/
theorem splitContraction : SplitContractionStatement := by
  intro F _ _ _ _ b n e a L h₀ h₁ he ha hLo hLc U P hd
  obtain ⟨δ, A, hδ, hA, hi, ho⟩ := bounds (F := F) L hLo hLc
  have hA' : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨x, hx, hsmall⟩ := NormedField.exists_norm_lt F (lt_min zero_lt_one (div_pos hδ hA'))
  let s := Units.mk0 x (norm_pos_iff.mp hx)
  have hs : ‖(s : F)‖ < 1 := (lt_min_iff.mp hsmall).1
  have hsA : ‖(s : F)‖ * A ≤ δ := ((lt_div_iff₀ hA').mp (lt_min_iff.mp hsmall).2).le
  have ht : Tendsto (fun k : ℕ => ((s ^ k : Fˣ) : F)) atTop (𝓝 0) := by
    simp only [Units.val_pow_eq_pow_val]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs
  obtain ⟨B, hB, hb⟩ := forward_bound (a s)
  -- Keep A for the two inclusions. The larger bound C also covers the return
  -- from level k + 1 to level k in the expanding direction.
  let C := max A (B * A)
  have hac : A ≤ C := le_max_left _ _
  have hc : ∀ (t : Fˣ) M, M ∈ scaledSubgroup L t → ‖M‖ ≤ C * ‖(t : F)‖ :=
    fun t M hm => (ho t M hm).trans (mul_le_mul_of_nonneg_right hac (norm_nonneg _))
  refine ⟨s, δ, C, hδ, hA.trans hac, hs, ht, hi, hc, ?_⟩
  intro K hK
  have hgood : ∀ᶠ M in 𝓝 0, Good e a M := (e.open_source.eventually_mem h₀).and hd
  have hnear := small hgood ht C
  have hL : ∀ᶠ k : ℕ in atTop, ∀ M ∈ scaledSubgroup L (s ^ k), Good e a M :=
    hnear.mono fun k hk M hm => hk M (hc _ M hm)
  refine ⟨exhaust ha h₀ h₁ he hgood ht hs hδ hi hL hK, cofinal ha h₀ h₁ he ht hs ho hL hK, ?_⟩
  filter_upwards [hL, hK, (tendsto_add_atTop_nat 1).eventually hL,
    (tendsto_add_atTop_nat 1).eventually hK, hnear] with k hk hKk hk' hKk' hn
  exact ⟨next_upper ha he hs hsA hi ho hk hk' hKk hKk',
    prev_lower ha he hs hsA hi ho hk hk' hKk hKk',
    next_ball he hA hs hB (le_max_right _ _) hb ho hk' hKk' hn⟩

end Langlands.Endoscopy.SplitBC
