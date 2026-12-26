import Langlands.Stabilization.Local.WeightedReal.GermTranslation
import Langlands.Stabilization.Local.WeightedReal.GermDeterminationProof
import Langlands.Stabilization.Local.WeightedReal.LogGermsProof
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Central translation in the archimedean test topology -/

noncomputable section

open Langlands.Endoscopy.GeometricTransfer ArchTest Langlands.Archimedean
open Langlands.Geometry.Manifold TopologicalSpace Filter Asymptotics
open scoped TensorProduct Manifold ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v w t s r

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type w} [TopologicalSpace G] [ChartedSpace V G] [Group G] [LieGroup 𝓘(ℝ, V) ∞ G]
  {B : Type t} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {p : G →* B}

local notation "I" => 𝓘(ℝ, V)

private lemma shift_support [ContinuousMul G] (z : G) (f : G → ℂ) {x : G}
    (hx : x ∈ tsupport (fun y => f (y * z))) : x * z ∈ tsupport f := by
  have hs : Function.support (fun y => f (y * z)) ⊆ (fun y => y * z) ⁻¹' tsupport f :=
    fun _ hy => subset_tsupport _ hy
  exact closure_minimal hs ((isClosed_tsupport f).preimage (continuous_id.mul continuous_const)) hx

private lemma source_shift : TranslationStable (source I G) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  intro z f
  refine ⟨((source I G).smooth f).comp (contMDiff_id.mul contMDiff_const), ?_⟩
  have hc : IsCompact (tsupport f.val) := f.property.2
  apply (hc.image (show Continuous (fun y : G => y * z⁻¹) from
    continuous_id.mul continuous_const)).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  exact ⟨x * z, shift_support z f.val hx, mul_inv_cancel_right _ _⟩

private lemma aux_shift {C : Type s} [Group C] (i : C →* G) (χ : C →* ℂˣ) :
    TranslationStable (auxiliary I p i χ) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  intro z f
  obtain ⟨K, hK⟩ := (auxiliary I p i χ).bounded f
  have hc := K.isCompact.image (show Continuous (fun y : B => y * (p z)⁻¹) from
    continuous_id.mul continuous_const)
  refine ⟨((auxiliary I p i χ).smooth f).comp (contMDiff_id.mul contMDiff_const),
    ⟨⟨_, hc⟩, ?_⟩, fun c x => ?_⟩
  · intro x hx
    exact ⟨p (x * z), hK (shift_support z f.val hx), by simp⟩
  · simp only [mul_assoc]
    exact f.property.2.2 c (x * z)

private lemma shift_word (z : G) (g f : smoothFunctions (G := G) I)
    (he : ∀ x, g.val x = f.val (x * z)) (w : List (GroupLieAlgebra I G)) (x : G) :
    (word I w g).val x = (word I w f).val (x * z) := by
  induction w generalizing x with
  | nil => exact he x
  | cons X w ih =>
    change leftRegularDirectionalValue I X (word I w g).val x =
      leftRegularDirectionalValue I X (word I w f).val (x * z)
    have e : (word I w g).val ∘ Inv.inv =
        fun y => ((word I w f).val ∘ Inv.inv) (z⁻¹ * y) := by
      funext y
      simp only [Function.comp_apply, mul_inv_rev, inv_inv, ih]
    rw [leftRegularDirectionalValue, leftRegularDirectionalValue, e,
      groupDirectionalValue_leftTranslation, mul_inv_rev]

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : P → G}

private lemma shift_lipschitz (hb : ContMDiff 𝓘(ℝ, P) I ∞ b) (h0 : b 0 = 1)
    {g : G → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (x : G) :
    ∃ C : ℝ, ∀ᶠ t : P × G in 𝓝 (0, x), ‖g (t.2 * b t.1) - g t.2‖ ≤ C * ‖t.1‖ := by
  let e := chartAt V x
  let F := fun t : P × V => g (e.symm t.2 * b t.1)
  have hx : x ∈ e.source := mem_chart_source V x
  have he : ContMDiffAt I I ∞ e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hF : ContDiffAt ℝ ∞ F (0, e x) := by
    apply ContMDiffAt.contDiffAt
    have hf : ContMDiffAt 𝓘(ℝ, P × V) 𝓘(ℝ, P) ∞ Prod.fst ((0 : P), e x) :=
      contDiff_fst.contDiffAt.contMDiffAt
    have hs : ContMDiffAt 𝓘(ℝ, P × V) I ∞ Prod.snd ((0 : P), e x) :=
      contDiff_snd.contDiffAt.contMDiffAt
    have h1 := he.comp (f := Prod.snd) ((0 : P), e x) hs
    have h2 := (hb 0).comp (f := Prod.fst) ((0 : P), e x) hf
    exact (hg _).comp _ (h1.mul h2)
  obtain ⟨C, U, hU, hl⟩ := (hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have ht : Tendsto (fun t : P × G => e t.2) (𝓝 (0,x)) (𝓝 (e x)) :=
    (e.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  refine ⟨C, ?_⟩
  filter_upwards [(continuousAt_fst.tendsto.prodMk_nhds ht).eventually hU,
    (tendsto_const_nhds.prodMk_nhds ht).eventually hU,
    continuousAt_snd (e.open_source.mem_nhds hx)] with t h1 h2 h3
  have h := hl.dist_le_mul (x := (t.1, e t.2)) h1 (y := (0, e t.2)) h2
  simpa [F, e.left_inv (show t.2 ∈ e.source from h3), h0, Prod.dist_eq,
    dist_eq_norm] using h

private lemma scaled_continuous (hb : ContMDiff 𝓘(ℝ, P) I ∞ b) (h0 : b 0 = 1)
    {g : G → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) :
    Continuous fun t : P × G =>
      (Real.sqrt ‖t.1‖ : ℂ)⁻¹ * (g (t.2 * b t.1) - g t.2) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  apply continuous_iff_continuousAt.mpr
  rintro ⟨H, x⟩
  by_cases hH : H = 0
  · subst H
    obtain ⟨C, hc⟩ := shift_lipschitz hb h0 hg x
    have ht : Tendsto (fun t : P × G => C * Real.sqrt ‖t.1‖) (𝓝 (0,x)) (𝓝 0) := by
      simpa [Pi.mul_def] using (continuous_const.mul continuous_fst.norm.sqrt :
        Continuous fun t : P × G => C * Real.sqrt ‖t.1‖).tendsto (0,x)
    unfold ContinuousAt
    simp only [norm_zero, Real.sqrt_zero, Complex.ofReal_zero, inv_zero, zero_mul]
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hc] with t h
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hz : t.1 = 0
    · simp [hz]
    have hp : 0 < Real.sqrt ‖t.1‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
    rw [inv_mul_le_iff₀ hp, mul_left_comm, Real.mul_self_sqrt (norm_nonneg _)]
    exact h
  · have hn : (Real.sqrt ‖H‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hH)).ne'
    have hv : ContinuousAt (fun t : P × G => (Real.sqrt ‖t.1‖ : ℂ)) (H,x) :=
      (Complex.continuous_ofReal.comp continuous_fst.norm.sqrt).continuousAt
    exact (hv.inv₀ hn).mul
      ((hg.continuous.comp (continuous_snd.mul (hb.continuous.comp continuous_fst))).sub
        (hg.continuous.comp continuous_snd)).continuousAt

variable {A : ArchTest.Space 𝓘(ℝ, V) G (p : G → B)}

private def variation (h : TranslationStable A) (b : P → G) (f : A.tests) (H : P) : A.tests :=
  (Real.sqrt ‖H‖ : ℂ)⁻¹ • (translateTest h (b H) f - f)

omit [IsTopologicalGroup B] in
private lemma variation_words (h : TranslationStable A) (hb : ContMDiff 𝓘(ℝ, P) I ∞ b)
    (h0 : b 0 = 1) (f : A.tests) : ContinuousWords (fun H => A.smoothMap (variation h b f H)) := by
  intro w
  let g := word I w (A.smoothMap f)
  have he (H : P) (x : G) :
      (word I w (A.smoothMap (translateTest h (b H) f))).val x = g.val (x * b H) :=
    shift_word (b H) _ (A.smoothMap f) (fun _ => rfl) w x
  simp only [variation, map_smul, map_sub, Submodule.coe_smul_of_tower,
    Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he]
  exact scaled_continuous hb h0 g.property

variable [FiniteDimensional ℝ P]

private lemma variation_stage (hp : Continuous p) (h : TranslationStable A)
    (hb : ContMDiff 𝓘(ℝ, P) I ∞ b) (h0 : b 0 = 1) (f : A.tests) :
    ∃ K : Compacts B, ∀ H ∈ Metric.closedBall (0 : P) 1, variation h b f H ∈ A.stage K := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨L, hL⟩ := A.bounded f
  let F := fun y : B × P => y.1 * (p (b y.2))⁻¹
  have hc : Continuous F := continuous_fst.mul (hp.comp (hb.continuous.comp continuous_snd)).inv
  let K : Compacts B := ⟨_, (L.isCompact.prod (isCompact_closedBall (0 : P) 1)).image hc⟩
  have ht (H : P) (hH : H ∈ Metric.closedBall (0 : P) 1) :
      translateTest h (b H) f ∈ A.stage K := by
    intro x hx
    exact ⟨(p (x * b H), H), ⟨hL (shift_support (b H) f.val hx), hH⟩, by simp [F]⟩
  have hf : f ∈ A.stage K := by
    have he : translateTest h (b 0) f = f := Subtype.ext (by
      funext x
      change f.val (x * b 0) = f.val x
      rw [h0, mul_one])
    rw [← he]
    exact ht 0 (Metric.mem_closedBall_self zero_le_one)
  exact ⟨K, fun H hH => (A.stage K).smul_mem _ ((A.stage K).sub_mem (ht H hH) hf)⟩

omit [FiniteDimensional ℝ P] [NormedSpace ℝ P] [IsTopologicalGroup B] in
private lemma words_tendsto (u : P → A.tests) (hu : ContinuousWords (fun H => A.smoothMap (u H)))
    {S : Set P} (hm : S ∈ 𝓝 (0 : P)) (K : Compacts B) (hK : ∀ H ∈ S, u H ∈ A.stage K)
    (d : A.tests →ₗ[ℂ] ℂ) (hd : Continuous[A.topology, _] d) :
    Tendsto (fun H => d (u H)) (𝓝 0) (𝓝 (d (u 0))) := by
  let v : S → A.stage K := fun H => ⟨_, hK H.val H.property⟩
  have hv : Continuous[_, A.stageTopology K] v := by
    refine A.stage_continuous K v ?_
    intro w
    have hco : Continuous (fun t : S × G => (t.1.val, t.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (hu w).comp hco
  let := A.topology
  let := A.stageTopology K
  have hc : Continuous (fun H : S => d (u H.val)) :=
    hd.comp ((A.inclusion_continuous K).comp hv)
  rw [← nhdsWithin_eq_nhds.mpr hm, tendsto_nhdsWithin_iff_subtype (mem_of_mem_nhds hm)]
  exact hc.tendsto ⟨0, mem_of_mem_nhds hm⟩

private lemma variation_tendsto (hp : Continuous p) (h : TranslationStable A)
    (hb : ContMDiff 𝓘(ℝ, P) I ∞ b) (h0 : b 0 = 1) (f : A.tests)
    (d : A.tests →ₗ[ℂ] ℂ) (hd : Continuous[A.topology, _] d) :
    Tendsto (fun H => d (variation h b f H)) (𝓝 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := variation_stage hp h hb h0 f
  have ht := words_tendsto (variation h b f) (variation_words h hb h0 f)
    (Metric.closedBall_mem_nhds _ one_pos) K hK d hd
  have hu : variation h b f 0 = 0 := by simp [variation]
  rwa [hu, map_zero] at ht

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

private lemma shift_weak (hp : Continuous p) (h : TranslationStable A) {b : a → G}
    (hb : ContMDiff 𝓘(ℝ, a) I ∞ b) (h0 : b 0 = 1)
    (d : A.tests →ₗ[ℂ] ℂ) (hd : Continuous[A.topology, _] d) (f : A.tests) :
    WeaklyEquivalent R a (fun H => d (translateTest h (b H.val) f)) (fun _ => d f) := by
  have ht := variation_tendsto hp h hb h0 f d hd
  have hbd : ∀ᶠ y in 𝓝 (0 : a), ‖d (variation h b f y)‖ < 1 :=
    ht.norm.eventually (gt_mem_nhds (by simp))
  refine ⟨1 / 2, by norm_num, fun c _ => IsBigO.of_bound 1 ?_⟩
  have hc : Tendsto (fun H : regular R a => H.val) (approach R a c) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  filter_upwards [hc.eventually hbd] with H hy
  simp only [Pi.sub_apply, one_mul, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hz : H.val = 0
  · have e : translateTest h (b H.val) f = f := Subtype.ext (by
      funext x
      change f.val (x * b H.val) = f.val x
      rw [hz, h0, mul_one])
    rw [e, sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  · have hpos := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
    simp only [variation, map_smul, map_sub, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_lt_iff₀ hpos, mul_one] at hy
    exact hy.le

private lemma weak_chain {f g k : regular R a → ℂ}
    (hf : WeaklyEquivalent R a f g) (hg : WeaklyEquivalent R a g k) :
    WeaklyEquivalent R a f k := by
  unfold WeaklyEquivalent at *
  simpa only [sub_add_sub_cancel] using hf.add hg

private lemma weak_swap {f g : regular R a → ℂ} (hf : WeaklyEquivalent R a f g) :
    WeaklyEquivalent R a g f := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨r, hr, fun c hc => ?_⟩
  rw [← neg_sub f g]
  exact (h c hc).neg_left

private lemma tensor_shift {D : Type r} [AddCommGroup D] [Module ℂ D]
    (F : regular R a → D →ₗ[ℂ] ℂ) (φ : D →ₗ[ℂ] ℂ)
    (h : ∀ d, WeaklyEquivalent R a (fun H => F H d) (fun _ => φ d))
    (z : logFunctions R a ⊗[ℂ] D) :
    WeaklyEquivalent R a (fun H => F H (evalLift R a D H z))
      (fun H => φ (evalLift R a D H z)) := by
  unfold WeaklyEquivalent
  induction z using TensorProduct.inductionOn with
  | tmul v d =>
    have he (H : regular R a) : evalLift R a D H (v ⊗ₜ[ℂ] d) = v.val H • d := rfl
    simp only [he, map_smul, smul_eq_mul]
    have he' : (fun H => v.val H * F H d) - (fun H => v.val H * φ d) =
        ((fun H => F H d) - fun _ => φ d) * v.val := by
      funext H
      simp only [Pi.mul_apply, Pi.sub_apply, mul_comm (v.val H), sub_mul]
    rw [he']
    exact logProduct R a _ v (h d)
  | add z w hz hw =>
    simp only [map_add]
    convert hz.add hw using 1
    funext H
    simp only [Pi.sub_apply, Pi.add_apply]
    abel

private lemma translated_detection (hp : Continuous p) (h : TranslationStable A) {b : a → G}
    (hb : ContMDiff 𝓘(ℝ, a) I ∞ b) (h0 : b 0 = 1) :
    TranslatedDetection.{u,v,w,t,r} R a h b := by
  intro X _ _ _ π hπ hs D z w
  have hdet : GermDeterminationStatement.{u,r,w,0} R a := germDetermination R a
  rw [hdet.1 X A.tests π hs D z w]
  apply forall_congr'
  intro f
  let L (g : A.tests) : D →ₗ[ℂ] ℂ :=
    { toFun d := d.val (π g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F := fun H : regular R a => L (translateTest h (b H.val) f)
  have hc (d : D) : WeaklyEquivalent R a (fun H => F H d) (fun _ => L f d) := by
    let := A.topology
    exact shift_weak hp h hb h0 (d.val.toLinearMap.comp π) (d.val.continuous.comp hπ) f
  have hz := tensor_shift (R := R) (a := a) (D := ↥D) F (L f) hc z
  have hw := tensor_shift (R := R) (a := a) (D := ↥D) F (L f) hc w
  exact ⟨fun e => weak_chain hz (weak_chain e (weak_swap hw)),
    fun e => weak_chain (weak_swap hz) (weak_chain e hw)⟩

theorem germTranslation (R : Finset E) (a : Submodule ℝ E)
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Type w) [TopologicalSpace G] [ChartedSpace V G] [Group G] [LieGroup 𝓘(ℝ, V) ∞ G] :
    GermTranslationStatement.{u,v,w,t,s,r} R a V G := by
  refine ⟨source_shift, ?_⟩
  intro B _ _ _ p hp
  refine ⟨fun _ _ i χ => aux_shift i χ, ?_⟩
  intro A h b hb h0 hcen
  exact ⟨fun H f x => congrArg f.val (hcen H x).eq.symm, shift_weak hp h hb h0,
    translated_detection hp h hb h0⟩

end Langlands.Stabilization.Local.WeightedReal.LogGerms
