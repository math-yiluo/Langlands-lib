import Langlands.Endoscopy.LieKernel.TorusBlockProfile

/-! # A compact open transversal up to the bounded subgroup of a torus -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.TorusCutoff

open Set Filter Topology MeasureTheory

variable {E : Type*} [NormedField E] {I : Type} [Fintype I]
  {Γ : Type*} [Group Γ] {T : Subgroup Γ} {h : Γ → ℝ}

/-- Properties of the ambient logarithmic height used in choosing the cutoff. -/
structure Length (h : Γ → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ h g
  one : h 1 = 0
  inv : ∀ g, h g⁻¹ = h g
  mul : ∀ g f, h (g * f) ≤ h g + h f

theorem Length.pow (L : Length h) (g : Γ) (n : ℕ) : h (g^n) ≤ n * h g := by
  induction n with
  | zero => simp [L.one]
  | succ n ih => rw [pow_succ, Nat.cast_succ]; linarith [L.mul (g^n) g]

namespace Frame

variable (A : Frame T h I E)

theorem wt_pow (s : T) (n : ℕ) (i : I) : A.wt (s^n) i = n * A.wt s i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, A.wt_mul, Pi.add_apply, ih, Nat.cast_succ]; ring

private theorem gap_eventually (a b : ℝ) (h : a ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 10 < |n * a + b| := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((10 + |b|) / |a|))] with n hn
  have hh := (div_lt_iff₀ (abs_pos.mpr h)).mp hn
  have hl := abs_sub (n*a + b) b
  rw [add_sub_cancel_right, abs_mul, Nat.abs_cast] at hl
  linarith

/-- A single subgroup point separates all distinct weights with a uniform gap. -/
theorem separating : ∃ s : T, A.Separates (A.wt s) ∧
    ∀ i j, A.wt s i < A.wt s j → A.wt s i + 10 < A.wt s j := by
  classical
  let P (p : I × I) (t : T) :=
    (∀ u, A.wt u p.1 = A.wt u p.2) ∨ 10 < |A.wt t p.1 - A.wt t p.2|
  have H (S : Finset (I × I)) : ∃ s, ∀ p ∈ S, P p s := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert p S _ ih =>
      obtain ⟨s, hs⟩ := ih
      by_cases hp : ∀ u, A.wt u p.1 = A.wt u p.2
      · refine ⟨s, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact Or.inl hp
        · exact hs q hq
      push Not at hp
      obtain ⟨u,hu⟩ := hp
      suffices ∀ᶠ n : ℕ in atTop, ∀ q ∈ insert p S, P q (u^n * s) by
        obtain ⟨n,hn⟩ := this.exists
        exact ⟨_,hn⟩
      apply (eventually_all_finite (insert p S).finite_toSet).mpr
      intro q hq
      by_cases he : A.wt u q.1 = A.wt u q.2
      · have hqs : q ∈ S := (Finset.mem_insert.mp hq).resolve_left (by rintro rfl; contradiction)
        filter_upwards with n
        simpa [P, A.wt_mul, A.wt_pow, he] using hs q hqs
      filter_upwards [gap_eventually _ (A.wt s q.1 - A.wt s q.2) (sub_ne_zero.mpr he)] with n hn
      right
      rw [A.wt_mul, Pi.add_apply, Pi.add_apply, A.wt_pow, A.wt_pow,
        show n * A.wt u q.1 + A.wt s q.1 - (n * A.wt u q.2 + A.wt s q.2) =
          n * (A.wt u q.1 - A.wt u q.2) + (A.wt s q.1 - A.wt s q.2) by ring]
      exact hn
  obtain ⟨s,hs⟩ := H Finset.univ
  refine ⟨s, fun i j he => ?_, fun i j hij => ?_⟩
  · exact (hs (i,j) (Finset.mem_univ _)).resolve_right (by simp [he])
  · have hj : 10 < |A.wt s j - A.wt s i| :=
      (hs (j,i) (Finset.mem_univ _)).resolve_left (fun h => hij.ne (h s).symm)
    rw [abs_of_pos (sub_pos.mpr hij)] at hj
    linarith

/-- Choose a bounded profile in each orbit that meets the ball. -/
def pick (d : I → ℝ) (R : ℝ) (g : Γ) : Γ :=
  Classical.epsilon fun f => h f ≤ R ∧ ∃ u : T, A.profile d f = A.wt u + A.profile d g

theorem pick_mul {d : I → ℝ} (hd : A.Separates d) (R : ℝ) (t : T) (g : Γ) :
    A.pick d R (t.val * g) = A.pick d R g := by
  unfold pick
  congr 1
  funext f
  apply propext
  apply and_congr_right
  intro _
  rw [A.profile_mul hd]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u*t, by rw [A.wt_mul, add_assoc, hu]⟩
  · rintro ⟨u, hu⟩
    exact ⟨u*t⁻¹, by rw [A.wt_mul, A.wt_inv, hu]; abel⟩

theorem pick_spec (d : I → ℝ) {R : ℝ} {g : Γ} (hg : h g ≤ R) :
    h (A.pick d R g) ≤ R ∧ ∃ u : T, A.profile d (A.pick d R g) = A.wt u + A.profile d g := by
  apply Classical.epsilon_spec (p := fun f => h f ≤ R ∧
    ∃ u : T, A.profile d f = A.wt u + A.profile d g)
  exact ⟨g,hg,1,by simp⟩

/-- The selected points above a ball, before multiplication by the fixed open subgroup. -/
def Selected (d : I → ℝ) (R : ℝ) (a : T) (z : Γ) : Prop :=
  ∃ (g : Γ) (t : T), h g ≤ R ∧ z = t.val * g ∧
    A.profile d z = A.wt a + A.profile d (A.pick d R g)

theorem selected_bounds [IsUltrametricDist E] (L : Length h) {s : T}
    (hd : A.Separates (A.wt s))
    (hs : ∀ i j, A.wt s i < A.wt s j → A.wt s i + 10 < A.wt s j)
    {R : ℝ} (hR : 1 ≤ R) {z : Γ} (hz : A.Selected (A.wt s) R (s ^ ⌈R + A.C⌉₊) z) :
    h z ≤ ((2+A.C) * h s.val + 3 + 3*A.C) * R ∧
    ∀ k, Small (A.M k) → A.profile (A.wt s) (k*z) = A.profile (A.wt s) z := by
  let B := R + A.C
  let n := ⌈B⌉₊
  let a := s ^ n
  have hC := A.Cpos
  have hb : 0 < B := by unfold B; linarith
  have hn : B ≤ (n : ℝ) := Nat.le_ceil B
  obtain ⟨g,t,hg,rfl,he⟩ := hz
  let d := A.wt s
  have hf := (A.pick_spec d hg).1
  have hdiff (i : I) : |A.wt t i - A.wt a i| ≤ 2*B := by
    rw [A.profile_mul hd] at he
    have h1 := congrFun he i
    change A.wt t i + A.profile d g i = A.wt a i + A.profile d (A.pick d R g) i at h1
    have h2 := A.profile_bounds d g i
    have h3 := A.profile_bounds d (A.pick d R g) i
    rw [L.inv] at h2 h3
    unfold B
    rw [abs_le]; constructor <;> linarith
  constructor
  · have hta := A.reflect (a⁻¹*t) (2*B) fun i => by
      rw [A.wt_mul, A.wt_inv, Pi.add_apply, Pi.neg_apply, add_comm, ← sub_eq_add_neg]
      exact hdiff i
    have ha : h a.val ≤ ((2 + A.C)*R) * h s.val := by
      change h ((s ^ n : T).val) ≤ _
      rw [Subgroup.coe_pow]
      refine (L.pow _ _).trans (mul_le_mul_of_nonneg_right ?_ (L.nonneg _))
      have hn' : (n : ℝ) < R + A.C + 1 := Nat.ceil_lt_add_one hb.le
      nlinarith
    have hmul := L.mul a.val (a⁻¹*t).val
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] at hmul
    rw [Subgroup.coe_mul, Subgroup.coe_inv] at hta
    unfold B at hta
    nlinarith [L.mul t.val g]
  · intro k hk
    refine A.profile_small hd g t hb (by unfold B; linarith) (by rw [L.inv]; unfold B; linarith)
      ?_ k hk
    intro i j hij
    have h1 := (abs_le.mp (hdiff i)).2
    have h2 := (abs_le.mp (hdiff j)).1
    dsimp only [a] at h1 h2
    rw [A.wt_pow] at h1 h2
    nlinarith [mul_lt_mul_of_pos_left (hs i j hij) (hb.trans_le hn)]

/-- The common kernel of the logarithmic weights. -/
def units : Subgroup T where
  carrier := {t | A.wt t = 0}
  one_mem' := A.wt_one
  mul_mem' := fun {x y} hx hy => by
    change A.wt (x * y) = 0
    rw [A.wt_mul, show A.wt x = 0 from hx, show A.wt y = 0 from hy, zero_add]
  inv_mem' := fun {x} hx => by
    change A.wt x⁻¹ = 0
    rw [A.wt_inv, show A.wt x = 0 from hx, neg_zero]

theorem small_units [IsUltrametricDist E] (t : T) (ht : Small (A.M t.val)) : t ∈ A.units := by
  change A.wt t = 0
  funext i
  have he (u : T) (hu : ∀ v, ‖A.M u.val v‖ = ‖v‖) : A.wt u i ≤ 0 := by
    classical
    have hl := norm_le_pi_norm (A.M u.val (Pi.single i 1)) i
    rw [hu, A.diag, Pi.single_eq_same, Pi.norm_single, norm_one, mul_one] at hl
    rw [← Real.exp_le_exp, Real.exp_zero]; exact hl
  have hi := he t⁻¹ (fun v => by rw [Subgroup.coe_inv, ← ht.norm_eq (A.M _ v), A.act_cancel])
  rw [A.wt_inv, Pi.neg_apply] at hi
  exact le_antisymm (he t ht.norm_eq) (neg_nonpos.mp hi)

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [IsUltrametricDist E] (K : Subgroup Γ)

/-- The union of the open left translates of the selected points. -/
def patch (d : I → ℝ) (R : ℝ) (a : T) : Set Γ :=
  {x | ∃ k ∈ K, ∃ z, A.Selected d R a z ∧ x = k * z}

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ]  [IsUltrametricDist E] in
theorem patch_mul (d : I → ℝ) (R : ℝ) (a : T) {k : Γ} (hk : k ∈ K) (x : Γ) :
    k*x ∈ A.patch K d R a ↔ x ∈ A.patch K d R a := by
  constructor
  · rintro ⟨l,hl,z,hz,he⟩
    exact ⟨k⁻¹*l, K.mul_mem (K.inv_mem hk) hl, z,hz,by rw [mul_assoc, ← he, inv_mul_cancel_left]⟩
  · rintro ⟨l,hl,z,hz,rfl⟩
    exact ⟨k*l,K.mul_mem hk hl,z,hz,(mul_assoc _ _ _).symm⟩

omit [IsUltrametricDist E] in
theorem patch_clopen (hK : IsOpen (K : Set Γ)) (d : I → ℝ) (R : ℝ) (a : T) :
    IsClopen (A.patch K d R a) := by
  have he (x : Γ) : ∀ᶠ y in 𝓝 x, y ∈ A.patch K d R a ↔ x ∈ A.patch K d R a := by
    have h1 : ∀ᶠ y in 𝓝 x, y*x⁻¹ ∈ K :=
      (continuous_id.mul continuous_const).continuousAt.eventually
        (hK.eventually_mem (by simp : x*x⁻¹ ∈ K))
    filter_upwards [h1] with y hy
    simpa using A.patch_mul K d R a hy x
  exact ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (he x).mono fun _ h' => mt h'.mp hx), isOpen_iff_mem_nhds.mpr fun x hx =>
    (he x).mono fun _ h' => h'.mpr hx⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ]  in
theorem patch_fibre (L : Length h) (hk : ∀ k ∈ K, Small (A.M k)) {s : T}
    (hd : A.Separates (A.wt s))
    (hs : ∀ i j, A.wt s i < A.wt s j → A.wt s i + 10 < A.wt s j)
    {R : ℝ} (hR : 1 ≤ R) {g : Γ} (hg : h g ≤ R) :
    ∃ v : T, ∀ t : T, t.val*g ∈ A.patch K (A.wt s) R (s ^ ⌈R + A.C⌉₊) ↔ v*t ∈ A.units := by
  let d := A.wt s
  let a := s ^ ⌈R + A.C⌉₊
  obtain ⟨u,hu⟩ := (A.pick_spec d hg).2
  refine ⟨(a*u)⁻¹, fun t => ?_⟩
  have he : (a*u)⁻¹ * t ∈ A.units ↔
      A.profile d (t.val*g) = A.wt a + A.profile d (A.pick d R g) := by
    change A.wt _ = 0 ↔ _
    rw [A.wt_mul, A.wt_inv, neg_add_eq_zero, A.wt_mul, hu, A.profile_mul hd,
      ← add_assoc, add_left_inj, eq_comm]
  rw [he]
  constructor
  · rintro ⟨k,hk',z,hz,hz'⟩
    have eq : A.profile d (t.val*g) = A.profile d z := by
      rw [hz']; exact (A.selected_bounds L hd hs hR hz).2 k (hk k hk')
    obtain ⟨f,l,_,rfl,hl⟩ := hz
    have heq : A.pick d R g = A.pick d R f := by
      rw [← A.pick_mul hd R t g, ← A.pick_mul hd R l f]
      unfold pick
      rw [eq]
    exact eq.trans (by rw [heq]; exact hl)
  · intro he'
    exact ⟨1,K.one_mem,_,⟨g,t,hg,rfl,he'⟩,(one_mul _).symm⟩

theorem cutoff (L : Length h) (hc : ∀ r, IsCompact {x | h x ≤ r}) (hT : IsClosed (T : Set Γ))
    (hK : IsOpen (K : Set Γ)) (hk : ∀ k ∈ K, Small (A.M k)) (hzero : ∀ k ∈ K, h k = 0)
    [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ R : ℝ, 1 ≤ R → ∃ w : Γ → ℂ, Continuous w ∧ HasCompactSupport w ∧
      (∀ g, ‖w g‖ ≤ c * R) ∧ (∀ g, w g ≠ 0 → h g ≤ c * R) ∧
      (∀ k ∈ K, ∀ g, w (k*g) = w g) ∧
      ∀ g, h g ≤ R → (∫ t : T, w (t.val*g) ∂μ) = 1 := by
  classical
  have hop : IsOpen (A.units : Set T) := by
    apply A.units.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset ((hK.preimage continuous_subtype_val).mem_nhds
      (show (1 : T) ∈ Subtype.val ⁻¹' (K : Set Γ) from K.one_mem)) fun t ht =>
        A.small_units _ (hk _ ht)
  have hcp : IsCompact (A.units : Set T) := by
    apply (hT.isClosedEmbedding_subtypeVal.isCompact_preimage (hc (0 + A.C))).of_isClosed_subset
      (A.units.isClosed_of_isOpen hop)
    intro t ht
    exact A.reflect t 0 (fun i => by rw [show A.wt t = 0 from ht]; simp)
  let b : ℂ := (μ.real A.units : ℂ)⁻¹
  have hb : μ.real A.units ≠ 0 := (ENNReal.toReal_pos (hop.measure_pos μ
    ⟨1,A.units.one_mem⟩).ne' hcp.measure_lt_top.ne).ne'
  obtain ⟨s,hd,hs⟩ := A.separating
  let D := (2+A.C) * h s.val + 3 + 3*A.C
  let c := max 1 (max ‖b‖ D)
  have hc1 : 1 ≤ c := le_max_left _ _
  refine ⟨c,hc1,fun R hR => ?_⟩
  let d := A.wt s
  let a := s ^ ⌈R + A.C⌉₊
  let U := A.patch K d R a
  have ho : IsClopen U := A.patch_clopen K hK d R a
  have hu : U ⊆ {x | h x ≤ c * R} := by
    rintro _ ⟨k,hk',z,hz,rfl⟩
    change h (k*z) ≤ _
    refine (L.mul _ _).trans ?_
    rw [hzero k hk',zero_add]
    exact (A.selected_bounds L hd hs hR hz).1.trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by linarith))
  refine ⟨U.indicator (fun _ => b), ho.continuous_indicator continuous_const,
    HasCompactSupport.intro ((hc _).of_isClosed_subset ho.isClosed hu)
      (fun x hx => indicator_of_notMem hx _), ?_, ?_, ?_, ?_⟩
  · intro g
    have hbc : ‖b‖ ≤ c := le_max_of_le_right (le_max_left _ _)
    have hcr := hbc.trans (le_mul_of_one_le_right (by linarith : 0 ≤ c) hR)
    by_cases hgu : g ∈ U
    · rwa [indicator_of_mem hgu]
    · rw [indicator_of_notMem hgu, norm_zero]; exact (norm_nonneg b).trans hcr
  · intro g hg
    exact hu (by_contra fun hgu => hg (indicator_of_notMem hgu _))
  · intro k hk' g
    simp only [indicator, show k*g ∈ U ↔ g ∈ U from A.patch_mul K d R a hk' g]
  · intro g hg
    obtain ⟨v,hv⟩ := A.patch_fibre K L hk hd hs hR hg
    let V : Set T := (fun t => v*t) ⁻¹' (A.units : Set T)
    have hV : MeasurableSet V := (hop.preimage (continuous_const.mul continuous_id)).measurableSet
    have he : (fun t : T => U.indicator (fun _ => b) (t.val*g)) = V.indicator (fun _ => b) := by
      funext t
      simp only [indicator, show t.val*g ∈ U ↔ t ∈ V from hv t]
    rw [he, integral_indicator_const b hV, Complex.real_smul]
    have hV' : μ.real V = μ.real A.units := by
      unfold Measure.real V
      rw [measure_preimage_mul]
    rw [hV']
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb)

end Frame
end Langlands.Endoscopy.LieKernel.TorusCutoff
