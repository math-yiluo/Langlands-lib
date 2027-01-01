import Langlands.Endoscopy.LieTrace.ConicDescentChart

/-! # Comparison with linear boxes in the transverse coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicDescent
open Filter MeasureTheory Metric Set HarmonicAnalysis HarmonicAnalysis.Distribution
open HarmonicAnalysis.UnitConjugation ConicGerm
open Hecke.TestFunction (pullback)
open scoped _root_.Topology NNReal

variable {F P H : Type} [NontriviallyNormedField F]
    [NormedAddCommGroup P] [NormedAddCommGroup H] [NormedSpace F P] [NormedSpace F H]

lemma unscale (b : Fˣ) {x y : P} {r : ℝ} (h : dist x y ≤ ‖(b : F)‖ * r) :
    dist (b⁻¹ • x) (b⁻¹ • y) ≤ r := by
  rw [dist_eq_norm, ← smul_sub, Units.smul_def, norm_smul,Units.val_inv_eq_inv_val,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr b.ne_zero), ← dist_eq_norm]
  exact h

lemma bound (K : SchwartzBruhat P) : ∃ C : ℝ, 0 < C ∧ ∀ x, K x ≠ 0 → ‖x‖ ≤ C := by
  obtain ⟨B,hB⟩ := K.hasCompactSupport.exists_bound_of_continuousOn (f := id)
    continuous_id.continuousOn
  exact ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx =>
    (hB x (subset_tsupport K hx)).trans (le_max_left _ _)⟩

lemma scale_bound {K : SchwartzBruhat P} {C : ℝ} (hK : ∀ x, K x ≠ 0 → ‖x‖ ≤ C)
    (b : Fˣ) {x : P} (hx : scalarDilation b K x ≠ 0) : ‖x‖ ≤ ‖(b : F)‖ * C := by
  have h := hK (b⁻¹ • x) hx
  rwa [Units.smul_def,norm_smul,Units.val_inv_eq_inv_val,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr b.ne_zero)] at h

section Estimate
variable {Q : (P × H) ≃ₜ (P × H)} {R : ℝ}

private theorem displacement (hR : 0 < R) (hi : Isometry Q)
    (hd : HasStrictFDerivAt Q (ContinuousLinearMap.id F (P × H)) 0)
    (hz : ∀ y : H, ‖y‖ ≤ R → Q (0,y) = (0,y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ z : P × H, ‖z‖ ≤ r →
      dist (Q z) z ≤ δ * ‖z.1‖ ∧ ‖z.1‖ ≤ ‖(Q z).1‖ := by
  obtain ⟨s,hs,ha⟩ := hd.approximates_deriv_on_nhds (c := ⟨δ,hδ.le⟩) (Or.inr hδ)
  obtain ⟨t,ht,hts⟩ := nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨min t R, lt_min ht hR,min_le_right _ _,fun z h => ?_⟩
  have hzt := h.trans (min_le_left _ _)
  have hzR := h.trans (min_le_right _ _)
  have hq : ‖Q z‖ = ‖z‖ := by
    simpa only [show Q 0 = 0 from hz 0 (by simpa using hR.le), dist_zero_right]
      using hi.dist_eq z 0
  have hx : ‖((0,z.2) : P × H)‖ ≤ t := by
    simpa using (norm_snd_le z).trans hzt
  constructor
  · have he := ha z (hts (mem_closedBall_zero_iff.mpr hzt)) (0,z.2)
      (hts (mem_closedBall_zero_iff.mpr hx))
    rw [hz _ ((norm_snd_le z).trans hzR), ContinuousLinearMap.id_apply, sub_sub_sub_cancel_right] at he
    rw [dist_eq_norm]
    simpa [Prod.norm_def] using! he
  · have hfix := hz (Q z).2 ((norm_snd_le (Q z)).trans (hq.le.trans hzR))
    have he := hi.dist_eq z (0,(Q z).2)
    rw [hfix,Prod.dist_eq,Prod.dist_eq] at he
    simpa using (le_max_left _ _).trans he.ge

private theorem compare (hR : 0 < R) (hi : Isometry Q)
    (hd : HasStrictFDerivAt Q (ContinuousLinearMap.id F (P × H)) 0)
    (hz : ∀ y : H, ‖y‖ ≤ R → Q (0,y) = (0,y))
    (K : SchwartzBruhat P) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ R ∧ ∀ b : Fˣ, ‖(b : F)‖ ≤ u →
    (∀ p, scalarDilation b K p ≠ 0 → ‖p‖ ≤ R) ∧
    ∀ f : SchwartzBruhat H, (∀ y, f y ≠ 0 → ‖y‖ ≤ u) →
    (∀ x y, dist x y ≤ ‖(b : F)‖ * ε → f x = f y) →
    pullback Q.symm (SchwartzBruhat.tensor (scalarDilation b K) f) =
      SchwartzBruhat.tensor (scalarDilation b K) f := by
  obtain ⟨C,hC,hK⟩ := bound K
  obtain ⟨t,ht,hKt⟩ := period K
  let δ := min t ε / C
  obtain ⟨r,hr,hrR,he⟩ := displacement hR hi hd hz (δ := δ) (div_pos (lt_min ht hε) hC)
  let u := min r (r / C)
  refine ⟨u, lt_min hr (div_pos hr hC), (min_le_left _ _).trans hrR, fun b hb => ?_⟩
  have hb' : ‖(b : F)‖ * C ≤ r := (le_div_iff₀ hC).mp (hb.trans (min_le_right _ _))
  refine ⟨fun p hp => (scale_bound hK b hp).trans (hb'.trans hrR),fun f hf hf' => ?_⟩
  let A := SchwartzBruhat.tensor (scalarDilation b K) f
  have hs (z : P × H) (h : A z ≠ 0) : ‖z‖ ≤ r ∧ ‖z.1‖ ≤ ‖(b : F)‖ * C := by
    have hp := scale_bound hK b (left_ne_zero_of_mul h)
    rw [Prod.norm_def]
    exact ⟨max_le (hp.trans hb') ((hf _ (right_ne_zero_of_mul h)).trans (min_le_left _ _)),hp⟩
  apply Hecke.TestFunction.ext
  intro x
  obtain ⟨z,rfl⟩ := Q.surjective x
  change A (Q.symm (Q z)) = A (Q z)
  rw [Q.symm_apply_apply]
  by_cases h : A z = 0 ∧ A (Q z) = 0
  · exact h.1.trans h.2.symm
  have hnorm : ‖Q z‖ = ‖z‖ := by
    simpa only [show Q 0 = 0 from hz 0 (by simpa using hR.le), dist_zero_right] using hi.dist_eq z 0
  have hv : ‖z‖ ≤ r ∧ ‖z.1‖ ≤ ‖(b : F)‖ * C := by
    by_cases ha : A z = 0
    · obtain ⟨hz',hp⟩ := hs _ (fun h' => h ⟨ha,h'⟩)
      rw [hnorm] at hz'
      exact ⟨hz',(he z hz').2.trans hp⟩
    exact hs z ha
  have hl : dist (Q z) z ≤ ‖(b : F)‖ * min t ε := calc
    _ ≤ δ * ‖z.1‖ := (he z hv.1).1
    _ ≤ δ * (‖(b : F)‖ * C) := mul_le_mul_of_nonneg_left hv.2
      (div_nonneg (le_min ht.le hε.le) hC.le)
    _ = _ := by unfold δ; field_simp
  rw [Prod.dist_eq,max_le_iff] at hl
  have hk := hKt _ _ (unscale b (hl.1.trans (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (norm_nonneg _))))
  have hh := hf' _ _ (hl.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)))
  exact (congrArg₂ (· * ·) hk hh).symm

end Estimate

variable [MeasurableSpace P]

/-- The normalized values of the distribution on linear boxes agree with the
transverse distribution when the moving scale is small compared to the period. -/
def Boxes (F : Type) [NontriviallyNormedField F] [NormedSpace F P]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ] [BorelSpace P]
    (T : Distribution (P × H)) (D : Distribution H) : Prop :=
  ∀ K : SchwartzBruhat P, ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧
    ∀ b : Fˣ, ‖(b : F)‖ ≤ u → ∀ f : SchwartzBruhat H, (∀ y, f y ≠ 0 → ‖y‖ ≤ u) →
    (∀ x y, dist x y ≤ ‖(b : F)‖ * ε → f x = f y) →
    T (SchwartzBruhat.tensor (scalarDilation b K) f) = ofMeasure μ (scalarDilation b K) * D f

variable [BorelSpace P] [ProperSpace P] [IsUltrametricDist P]
    {μ : Measure P} [μ.IsAddHaarMeasure] {T : Distribution (P × H)} {D : Distribution H}

theorem boxes [ProperSpace H] [IsUltrametricDist H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure P) (ν : Measure H) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {q : P × H → P × H} (hd : HasStrictFDerivAt q (ContinuousLinearMap.id F (P × H)) 0)
    (hz : ∀ y, q (0,y) = (0,y))
    (hg : ∀ᶠ p in 𝓝 (0 : P), ∃ g : (P × H) ≃ₜ (P × H), Isometry g ∧
      pushforward g T = T ∧ ∀ y : H, q (p,y) = g (0,y)) :
    ∃ D : Distribution H, Boxes F μ T D ∧ (DensityAt ν D 0 → DensityAt (μ.prod ν) T 0) := by
  obtain ⟨Q,D,R,hR,hi,hQ,h0,hD,hden⟩ := chart μ ν hd hz hg
  refine ⟨D,?_,hden⟩
  intro K ε hε
  obtain ⟨u,hu,huR,h⟩ := compare hR hi hQ h0 K hε
  refine ⟨u,hu,fun b hb f hf hf' => ?_⟩
  have he := hD _ (h b hb).1 f (fun y hy => (hf y hy).trans huR)
  rwa [pushforward_apply,(h b hb).2 f hf hf'] at he

omit [MeasurableSpace P] [BorelSpace P] in
lemma dilate_ball (b : Fˣ) :
    scalarDilation b (ballTest zero_lt_one (0 : P)) =
      ballTest (norm_pos_iff.mpr b.ne_zero) (0 : P) := by
  apply Hecke.TestFunction.ext
  intro x
  simp only [scalarDilation_apply, ballTest_apply, dist_zero_right, Units.smul_def, norm_smul,
    Units.val_inv_eq_inv_val,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr b.ne_zero),mul_one]

omit [NormedSpace F H] in
/-- One neighborhood works for every symmetry with the same pullback of
    the unit ball in the moving space. -/
theorem Boxes.symmetry (h : Boxes F μ T D) (K : SchwartzBruhat P) :
    ∃ U ∈ 𝓝 (0 : H), ∀ (A : P ≃L[F] P) (B : H → H) (c : ℂ),
    MeasurePreserving A μ μ → (∀ x, K x = ballTest zero_lt_one (0 : P) (A x)) →
    ScalesOn T univ (fun z => (A z.1,B z.2)) c → ScalesOn D U B c := by
  let K₀ := ballTest zero_lt_one (0 : P)
  obtain ⟨r,hr,h₀⟩ := h K₀ 1 zero_lt_one
  obtain ⟨s,hs,h₁⟩ := h K 1 zero_lt_one
  refine ⟨closedBall 0 (min r s),closedBall_mem_nhds _ (lt_min hr hs),?_⟩
  intro A B c hA hK ht f g hf hg he
  obtain ⟨t,ht',htf⟩ := period f
  obtain ⟨w,hw,hwg⟩ := period g
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt F (lt_min (lt_min hr hs) (lt_min ht' hw))
  let b := Units.mk0 a (norm_pos_iff.mp ha)
  obtain ⟨⟨hbr,hbs⟩,hbt,hbw⟩ := show (‖(b : F)‖ ≤ r ∧ ‖(b : F)‖ ≤ s) ∧
      ‖(b : F)‖ ≤ t ∧ ‖(b : F)‖ ≤ w from by simpa only [le_min_iff] using! ha'.le
  have e := ht (SchwartzBruhat.tensor (scalarDilation b K₀) f)
    (SchwartzBruhat.tensor (scalarDilation b K) g) (subset_univ _) (subset_univ _) (fun z => by
      change K (b⁻¹ • z.1) * g z.2 = K₀ (b⁻¹ • A z.1) * f (B z.2)
      rw [he,hK,Units.smul_def,Units.smul_def,map_smul])
  have em : ofMeasure μ (scalarDilation b K) = ofMeasure μ (scalarDilation b K₀) := by
    rw [ofMeasure_apply,ofMeasure_apply, ← hA.integral_comp A.toHomeomorph.toMeasurableEquiv.measurableEmbedding (scalarDilation b K₀ : P → ℂ)]
    apply integral_congr_ae
    filter_upwards [] with x
    change K (b⁻¹ • x) = K₀ (b⁻¹ • A x)
    rw [hK,Units.smul_def,Units.smul_def,map_smul]
  rw [h₀ b hbr f (fun y hy => (le_min_iff.mp (mem_closedBall_zero_iff.mp (hf hy))).1)
      (fun x y hxy => htf x y (hxy.trans (by rwa [mul_one]))),
    h₁ b hbs g (fun y hy => (le_min_iff.mp (mem_closedBall_zero_iff.mp (hg hy))).2)
      (fun x y hxy => hwg x y (hxy.trans (by rwa [mul_one]))),em,mul_left_comm c] at e
  apply mul_left_cancel₀ _ e
  unfold K₀
  rw [dilate_ball]
  exact ballIntegral_ne μ _ _

end Langlands.Endoscopy.LieTrace.ConicDescent
