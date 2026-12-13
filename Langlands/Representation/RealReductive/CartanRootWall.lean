import Langlands.Representation.RealReductive.CartanRootLocalLog

/-! # Cartan shifts avoiding root walls -/

noncomputable section

set_option autoImplicit false
open Filter Set Langlands.LinearLieGroup
open scoped Topology
namespace Langlands.RealReductive.RealReductiveGroup

universe u v

/-- Radial compression of a root value into the unit disk. -/
def compressRoot (a : ℂ) : ℂ := a / (↑(1 + ‖a‖ : ℝ) : ℂ)

/-- Shifted Weyl denominator factor expressed in terms of a compressed root value. -/
def shiftedRootFactor (b z : ℂ) : ℂ := ↑(1 - ‖b‖ : ℝ) - b * Complex.exp z

theorem continuous_shiftedRootFactor : Continuous fun p : ℂ × ℂ => shiftedRootFactor p.1 p.2 := by
  unfold shiftedRootFactor
  fun_prop

private theorem compressRoot_gap (a : ℂ) : 1 - ‖compressRoot a‖ = 1 / (1 + ‖a‖) := by
  rw [compressRoot, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

theorem shiftedRootFactor_compressRoot (a z : ℂ) :
    shiftedRootFactor (compressRoot a) z = (1 - a * Complex.exp z) / (↑(1 + ‖a‖ : ℝ) : ℂ) := by
  rw [shiftedRootFactor, compressRoot_gap, Complex.ofReal_div, Complex.ofReal_one,
    compressRoot, div_mul_eq_mul_div, sub_div]

variable {ι : Type*}

theorem exists_compressRoot_limit (F : Ultrafilter ι) (a : ι → ℂ) :
    ∃ b : ℂ, Tendsto (fun n => compressRoot (a n)) (F : Filter ι) (𝓝 b) := by
  have hm (n : ι) : compressRoot (a n) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_nonneg, compressRoot_gap]
    positivity
  obtain ⟨b, _, hb⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds'
    (F.map fun n => compressRoot (a n)) (show ∀ᶠ n in (F : Filter ι), _ from Eventually.of_forall hm)
  exact ⟨b, hb⟩

private theorem root_tendsto_one {F : Filter ι} {a : ι → ℂ} {b : ℂ}
    (hb : Tendsto (fun n => compressRoot (a n)) F (𝓝 b)) (hz : shiftedRootFactor b 0 = 0) :
    Tendsto a F (𝓝 1) := by
  rw [shiftedRootFactor, Complex.exp_zero, mul_one, sub_eq_zero] at hz
  have hne : b ≠ 0 := by
    intro h
    simp [h] at hz
  have ht := hb.div ((Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hb.norm))
    (by rw [hz]; exact hne : (↑(1 - ‖b‖ : ℝ) : ℂ) ≠ 0)
  rw [hz, div_self hne] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change compressRoot (a n) / ↑(1 - ‖compressRoot (a n)‖ : ℝ) = a n
  rw [compressRoot_gap, Complex.ofReal_div, Complex.ofReal_one,
    compressRoot, div_div_div_cancel_right₀ (by exact_mod_cast (show 1 + ‖a n‖ ≠ 0 by positivity)),
    div_one]

private theorem exists_log_sign (F : Ultrafilter ι) (a : ι → ℂ)
    (ha : ∀ n, a n ≠ 0) (hne : ∀ n, a n ≠ 1) :
    ∃ ℓ : ℂ →L[ℝ] ℝ, ∀ᶠ n in (F : Filter ι), 0 < ℓ (Complex.log (a n)) := by
  have h : ∀ᶠ n in (F : Filter ι), 0 < (Complex.log (a n)).re ∨
      (Complex.log (a n)).re < 0 ∨ 0 < (Complex.log (a n)).im ∨ (Complex.log (a n)).im < 0 := by
    refine Eventually.of_forall fun n => ?_
    by_contra! h
    have he : Complex.log (a n) = 0 := Complex.ext (le_antisymm h.1 h.2.1)
      (le_antisymm h.2.2.1 h.2.2.2)
    exact hne n (by rw [← Complex.exp_log (ha n), he, Complex.exp_zero])
  simp only [Ultrafilter.eventually_or] at h
  rcases h with h | h | h | h
  · exact ⟨Complex.reCLM, h⟩
  · exact ⟨-Complex.reCLM, h.mono fun _ hn => neg_pos.mpr hn⟩
  · exact ⟨Complex.imCLM, h⟩
  · exact ⟨-Complex.imCLM, h.mono fun _ hn => neg_pos.mpr hn⟩

private theorem small_exp_ne_one {z : ℂ} (hz : ‖z‖ < Real.pi) (hne : z ≠ 0) :
    Complex.exp z ≠ 1 := by
  have h := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hz)
  intro he
  exact hne (by rw [← Complex.log_exp h.1 h.2.le, he, Complex.log_one])

private theorem wall_radius {F : Filter ι} {a : ι → ℂ} {b : ℂ} {ℓ : ℂ →L[ℝ] ℝ}
    (ha : ∀ n, a n ≠ 0) (hb : Tendsto (fun n => compressRoot (a n)) F (𝓝 b))
    (hs : ∀ᶠ n in F, 0 < ℓ (Complex.log (a n))) :
    ∃ r : ℝ, 0 < r ∧
      (∀ z : ℂ, ‖z‖ < r → (Tendsto a F (𝓝 1) → 0 < ℓ z) → shiftedRootFactor b z ≠ 0) ∧
      ∀ᶠ n in F, ∀ z : ℂ, ‖z‖ < r → (Tendsto a F (𝓝 1) → 0 < ℓ z) →
        ∀ t ∈ Icc (0 : ℝ) 1, a n * Complex.exp (t • z) ≠ 1 := by
  have htz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  by_cases hz : shiftedRootFactor b 0 = 0
  · have hlim := root_tendsto_one hb hz
    have hlog := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hlim
    rw [Complex.log_one] at hlog
    have hp := Real.pi_pos
    refine ⟨Real.pi / 2, by positivity, ?_, ?_⟩
    · intro z hzr hsz
      rw [shiftedRootFactor, Complex.exp_zero, mul_one, sub_eq_zero] at hz
      have hne : b ≠ 0 := by intro h; simp [h] at hz
      rw [shiftedRootFactor, hz, sub_ne_zero]
      intro he
      have hzn : z ≠ 0 := fun h => (hsz hlim).ne (by rw [h, map_zero])
      exact small_exp_ne_one (hzr.trans (half_lt_self hp)) hzn
        (mul_left_cancel₀ hne (he.symm.trans (mul_one b).symm))
    · filter_upwards [hs, hlog.eventually (Metric.ball_mem_nhds _ (half_pos hp))] with n hn hl
      rw [Function.comp_apply, dist_zero_right] at hl
      intro z hzr hsz t ht
      have hne : Complex.log (a n) + t • z ≠ 0 := by
        intro h
        have he := congrArg ℓ h
        rw [map_add, map_smul, smul_eq_mul, map_zero] at he
        exact (add_pos_of_pos_of_nonneg hn (mul_nonneg ht.1 (hsz hlim).le)).ne' he
      have hr := norm_add_le (Complex.log (a n)) (t • z)
      have hn' := small_exp_ne_one (hr.trans_lt (by linarith [htz t ht z])) hne
      rwa [Complex.exp_add, Complex.exp_log (ha n)] at hn'
  · obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp
      ((continuous_shiftedRootFactor.continuousAt (x := (b,0))).eventually (eventually_ne_nhds hz))
    obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r,hr, fun z hzr _ => h (show (b,z) ∈ U ×ˢ V from
      ⟨mem_of_mem_nhds hU, hVr (by rwa [Metric.mem_ball, dist_zero_right])⟩), ?_⟩
    filter_upwards [hb.eventually hU] with n hn
    intro z hzr _ t ht he
    have hne : shiftedRootFactor (compressRoot (a n)) (t • z) ≠ 0 :=
      h (show (_,_) ∈ U ×ˢ V from ⟨hn, hVr (Metric.mem_ball.mpr (by
        rw [dist_zero_right]; exact (htz t ht z).trans_lt hzr))⟩)
    exact hne (by rw [shiftedRootFactor_compressRoot, he, sub_self, zero_div])

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- A common open set of shifts with nonvanishing limiting factors, reachable
from the original points by straight segments in the complement of the walls. -/
theorem exists_open_cartan_shifts (h𝔱 : R.IsThetaStableCartan 𝔱)
    {J : Type*} [Finite J] (F : Ultrafilter ι) (g : ι → R.cartanSubgroup 𝔱)
    (α : J → 𝔱 →ₗ[ℝ] ℂ) (ha : ∀ i, R.IsCartanRoot 𝔱 (α i))
    (a : J → ι → ℂ) (he : ∀ i n, a i n = R.cartanRootCharacter 𝔱 (α i) (g n))
    (hne : ∀ i n, a i n ≠ 1) :
    ∃ (b : J → ℂ) (U : Set 𝔱), IsOpen U ∧ U.Nonempty ∧
      (∀ i, Tendsto (fun n => compressRoot (a i n)) (F : Filter ι) (𝓝 (b i))) ∧
      (∀ x ∈ U, ∀ i, shiftedRootFactor (b i) (α i x) ≠ 0) ∧
      ∀ᶠ n in (F : Filter ι), ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
        a i n * Complex.exp (α i (t • x)) ≠ 1 := by
  have h0 (i : J) (n : ι) : a i n ≠ 0 := by rw [he]; exact Units.ne_zero _
  choose b hb using fun i => exists_compressRoot_limit F (a i)
  choose ℓ hℓ using fun i => exists_log_sign F (a i) (h0 i) (hne i)
  choose r hr hfac hseg using fun i => wall_radius (h0 i) (hb i) (hℓ i)
  let U := {x : 𝔱 | ∀ i, ‖α i x‖ < r i ∧ (Tendsto (a i) (F : Filter ι) (𝓝 1) → 0 < ℓ i (α i x))}
  refine ⟨b, U, ?_, ?_, hb, fun x hx i => hfac i _ (hx i).1 (hx i).2, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply eventually_all.mpr
    intro i
    have hc := (α i).continuous_of_finiteDimensional
    refine ((hc.norm.continuousAt).eventually (gt_mem_nhds (hx i).1)).and ?_
    by_cases h : Tendsto (a i) (F : Filter ι) (𝓝 1)
    · exact (((ℓ i).continuous.comp hc).continuousAt.eventually (lt_mem_nhds ((hx i).2 h))).mono
        fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h' => (h h').elim
  · obtain ⟨n, ⟨Y, hY⟩, hs⟩ := ((eventually_exists_cartan_root_log h𝔱 F g α ha).and
      (eventually_all.mpr hℓ)).exists
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ‖α i (t • Y)‖ < r i := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous fun t : ℝ => ‖α i (t • Y)‖ :=
        ((α i).continuous_of_finiteDimensional.comp (continuous_id.smul continuous_const)).norm
      exact (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
        (gt_mem_nhds (show ‖α i ((0 : ℝ) • Y)‖ < r i by simpa using hr i))
    obtain ⟨t, ht, ht0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    refine ⟨t • Y, fun i => ⟨ht i, fun hi => ?_⟩⟩
    rw [map_smul, map_smul, smul_eq_mul]
    apply mul_pos ht0
    change Tendsto (fun n => a i n) (F : Filter ι) (𝓝 1) at hi
    simp_rw [he] at hi
    rw [hY i hi, ← he]
    exact hs i
  · filter_upwards [eventually_all.mpr hseg] with n hn
    intro x hx t ht i
    rw [map_smul]
    exact hn i _ (hx i).1 (hx i).2 t ht

end Langlands.RealReductive.RealReductiveGroup
