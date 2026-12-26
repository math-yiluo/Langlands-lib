import Langlands.Endoscopy.Archimedean.CentralTests
import Langlands.Endoscopy.Archimedean.CompactOrbitsProof
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Analysis.CompactManifoldVectorIntegral
import Langlands.Representation.RealReductive.Induction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Central averaging and compact types -/

noncomputable section
open MeasureTheory Set Filter Langlands.RealReductive Langlands.LinearLieGroup
open Langlands.Analysis Langlands.FiniteVectors
open scoped Manifold ContDiff Pointwise Topology

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe p u v

namespace Central

variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} [TopologicalSpace X]
  {B : TwistedSpace G X} {δ : X} {C : Subgroup G} [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure] (χ : C →* ℂ)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private theorem smooth_integral (hC : IsClosed (C : Set G)) (hχ : Continuous χ)
    {f : G → ℂ} (hf : f ∈ GlobalTestFunction R) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => ∫ c : C, χ c * f (c.val * g) ∂μ) := by
  let := R.lieGroup ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ f := hf.1
  have ht : IsCompact (tsupport f) := hf.2
  intro g
  obtain ⟨U, hu, _, hU⟩ := local_compact_nhds (univ_mem : univ ∈ 𝓝 g)
  let S : Set C := Subtype.val ⁻¹' (tsupport f * U⁻¹)
  have hS : IsCompact S := hC.isClosedEmbedding_subtypeVal.isCompact_preimage (ht.mul hU.inv)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ν : Measure S := μ.comap Subtype.val
  let : IsFiniteMeasure ν := ⟨by
    change (μ.comap (Subtype.val : S → C)) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hS.measurableSet).comap_apply, image_univ,
      Subtype.range_coe]
    exact hS.measure_lt_top⟩
  let j : C(S, G) := ⟨fun c => c.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
  let w : C(S, ℂ) := ⟨fun c => χ c.val, hχ.comp continuous_subtype_val⟩
  have hh : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ (fun p : G × G => f (p.2 * p.1)) :=
    hs.comp (contMDiff_snd.mul contMDiff_fst)
  apply ((CompactManifoldVectorIntegral.contMDiff_weightedIntegral ν w j hh) g).congr_of_eventuallyEq
  filter_upwards [hu] with x hx
  symm
  refine (integral_subtype_comap hS.measurableSet (fun c : C => χ c * f (c.val * x))).trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro c hc
  suffices f (c.val * x) = 0 by simp [this]
  by_contra hn
  exact hc ⟨c.val * x, subset_tsupport _ hn, x⁻¹, by simpa using hx, by simp⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace C] [BorelSpace C] in
private theorem commute (hc : C ≤ Subgroup.center G) (c : C) (g : G) :
    c.val * g = g * c.val := ((Subgroup.mem_center_iff.mp (hc c.property)) g).symm

omit [T2Space G] [TopologicalSpace X] [μ.IsHaarMeasure] in
private theorem covariant [μ.IsMulLeftInvariant]
    (hc : C ≤ Subgroup.center G) (f : X → ℂ) (c : C) (x : X) :
    χ c * (∫ a : C, χ a * f (B.left a.val (B.left c.val x)) ∂μ) =
      ∫ a : C, χ a * f (B.left a.val x) ∂μ := by
  rw [← integral_const_mul, ← integral_mul_left_eq_self (μ := μ)
    (fun a : C => χ a * f (B.left a.val x)) c]
  apply integral_congr_ae (ae_of_all _ fun a => ?_)
  rw [← B.mul_left, commute hc a, Subgroup.coe_mul, map_mul, mul_assoc]

omit [T2Space G] [TopologicalSpace X] in
private theorem integrable (hC : IsClosed (C : Set G)) (hχ : Continuous χ)
    (f : OmegaRepresentation.tests R B) (x : X) :
    Integrable (fun c : C => χ c * f.val (B.left c.val x)) μ := by
  have hs : Continuous (fun g => f.val (B.left g x)) := (f.property x).1.continuous
  have ht : IsCompact (tsupport (fun g => f.val (B.left g x))) := (f.property x).2
  apply (hχ.mul (hs.comp continuous_subtype_val)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hC.isClosedEmbedding_subtypeVal.isCompact_preimage ht)
  intro c hc
  have hz := image_eq_zero_of_notMem_tsupport
    (show c.val ∉ tsupport (fun g => f.val (B.left g x)) from hc)
  exact mul_eq_zero_of_right _ hz

def average (hc : C ≤ Subgroup.center G) (hC : IsClosed (C : Set G)) (hχ : Continuous χ) :
    OmegaRepresentation.tests R B →ₗ[ℂ] centralSpace R B δ C χ where
  toFun f := ⟨fun x => ∫ a : C, χ a * f.val (B.left a.val x) ∂μ, by
    refine ⟨?_, covariant μ χ hc f.val, tsupport (fun g => f.val (B.left g δ)),
      (f.property δ).2, ?_⟩
    · simp_rw [← B.mul_left]
      exact smooth_integral μ χ hC hχ (f.property δ)
    · intro g hg
      by_contra hn
      apply hg
      apply integral_eq_zero_of_ae
      apply ae_of_all
      intro c
      change χ c * f.val (B.left c.val (B.left g δ)) = 0
      rw [← B.mul_left]
      refine mul_eq_zero_of_right _ ?_
      by_contra he
      exact hn ⟨c.val⁻¹, C.inv_mem c.property, c.val * g, subset_tsupport _ he, by simp⟩⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (integrable μ χ hC hχ f x) (integrable μ χ hC hχ g x)
  map_smul' z f := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ z, integral_const_mul]

private theorem restrict_types {K V : Type*} [Group K] [TopologicalSpace K]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V) {U : Submodule ℂ V}
    (P : U →ₗ[ℂ] V) (stable : ∀ k (u : U), ρ k u.val ∈ U)
    (equiv : ∀ k (u : U), P ⟨ρ k u.val, stable k u⟩ = ρ k (P u))
    (u : U) {Ω : Set (KType K)} (h : u.val ∈ typeSum ρ Ω) :
    P u ∈ typeSum ρ Ω := by
  let S := orbitSubrepresentation ρ u.val
  have hs : S.toSubmodule ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨k,rfl⟩
    exact stable k u)
  let T : S.toRepresentation.IntertwiningMap ρ :=
    { toLinearMap := P.comp (Submodule.inclusion hs)
      isIntertwining' := fun k => LinearMap.ext fun z => equiv k (Submodule.inclusion hs z) }
  let x : S.toSubmodule := ⟨u.val, self_mem_orbitSpan ρ u.val⟩
  have ht : typeSum S.toRepresentation Ω = ⊤ := (mem_typeSum_iff ρ Ω u.val).mp h
  exact map_typeSum T (show x ∈ typeSum S.toRepresentation Ω by rw [ht]; trivial)

theorem average_types (hB : B.IsTopological) (δ : X)
    (hc : C ≤ Subgroup.center G) (hC : IsClosed (C : Set G)) (hχ : Continuous χ)
    (f : OmegaRepresentation.tests R B) (Ω : Set (KType R.maximalCompact)) :
    let A := Tests.smooth R B hB δ
    let P := average (R := R) (B := B) (δ := δ) μ χ hc hC hχ
    (f.val ∈ typeSum A.left Ω → (P f).val ∈ typeSum A.left Ω) ∧
    (f.val ∈ typeSum A.right Ω → (P f).val ∈ typeSum A.right Ω) := by
  let := R.lieGroup ∞
  intro A P
  let Q := (centralSpace R B δ C χ).subtype.comp P
  constructor
  · refine restrict_types (V := X → ℂ) (K := R.maximalCompact) A.left Q ?_ ?_ f
    · intro k u x
      change (fun g => u.val (B.left k.val⁻¹ (B.left g x))) ∈ GlobalTestFunction R
      simp_rw [← B.mul_left]
      have hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => u.val (B.left g x)) := (u.property x).1
      exact ⟨hu.comp (contMDiff_const.mul contMDiff_id),
        (u.property x).2.comp_homeomorph (Homeomorph.mulLeft k.val⁻¹)⟩
    · intro k u
      funext x
      change (∫ c : C, χ c * u.val (B.left k.val⁻¹ (B.left c.val x)) ∂μ) =
        ∫ c : C, χ c * u.val (B.left c.val (B.left k.val⁻¹ x)) ∂μ
      simp_rw [← B.mul_left, commute hc _ k.val⁻¹]
  · refine restrict_types (V := X → ℂ) (K := R.maximalCompact) A.right Q ?_ ?_ f
    · intro k u x
      change (fun g => u.val (B.right (B.left g x) k.val)) ∈ GlobalTestFunction R
      simp_rw [B.commute]
      exact u.property (B.right x k.val)
    · intro k u
      funext x
      change (∫ c : C, χ c * u.val (B.right (B.left c.val x) k.val) ∂μ) =
        ∫ c : C, χ c * u.val (B.left c.val (B.right x k.val)) ∂μ
      simp_rw [B.commute]

local notation "K" => R.maximalCompact
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private theorem bump (θ : G ≃ₜ* G) {S : Set G} (hS : IsCompact S) :
    ∃ b : G → ℝ, (fun g => (b g : ℂ)) ∈ GlobalTestFunction R ∧
      (∀ g, 0 ≤ b g) ∧ (∀ g ∈ S, b g = 1) ∧
      ∀ (k l : K) g, b (k.val⁻¹ * g * θ l.val) = b g := by
  let := R.lieGroup ∞
  let := R.secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let ν := R.maximalCompactHaar
  have hk : IsCompact (K : Set G) := R.isMaximalCompact.1
  have ht := hk.image θ.continuous
  have ho := (hk.inv.mul hS).mul ht
  obtain ⟨T, hT, hi, _⟩ := exists_compact_between ho isOpen_univ (subset_univ _)
  obtain ⟨φ, hd, hr, hs, he⟩ := exists_contMDiff_support_eq_eq_one_iff I (n := ⊤)
    isOpen_interior ho.isClosed hi
  let a (g : G) := ∫ l : K, φ (g * θ l.val) ∂ν
  let b (g : G) := ∫ k : K, a (k.val⁻¹ * g) ∂ν
  have ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => (a g : ℂ)) := by
    let H (p : G × G) : ℂ := φ (p.1 * p.2)
    let j : C(K, G) := ⟨fun l => θ l.val, θ.continuous.comp continuous_subtype_val⟩
    have hH : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ H :=
      Complex.ofRealCLM.contDiff.contMDiff.comp (hd.comp (contMDiff_fst.mul contMDiff_snd))
    have h := CompactManifoldVectorIntegral.contMDiff_weightedIntegral ν (1 : C(K, ℂ)) j hH
    simpa only [a, integral_complex_ofReal, ContinuousMap.one_apply, one_smul,
      ContinuousMap.coe_mk, H, j] using h
  have hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => (b g : ℂ)) := by
    let H (p : G × G) : ℂ := a (p.2⁻¹ * p.1)
    let j : C(K, G) := ⟨Subtype.val, continuous_subtype_val⟩
    have hH : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ H :=
      ha.comp (contMDiff_snd.inv.mul contMDiff_fst)
    have h := CompactManifoldVectorIntegral.contMDiff_weightedIntegral ν (1 : C(K, ℂ)) j hH
    simpa only [b, integral_complex_ofReal, ContinuousMap.one_apply, one_smul,
      ContinuousMap.coe_mk, H, j] using h
  refine ⟨b, ⟨hb, ?_⟩, fun g => integral_nonneg (fun k =>
    integral_nonneg fun l => (hr (mem_range_self _)).1), ?_, ?_⟩
  · refine HasCompactSupport.intro ((hk.mul hT).mul ht.inv) ?_
    intro g hg
    suffices h : b g = 0 by simp [h]
    apply integral_eq_zero_of_ae
    filter_upwards with k
    apply integral_eq_zero_of_ae
    filter_upwards with l
    by_contra hn
    have h : k.val⁻¹ * g * θ l.val ∈ Function.support φ := hn
    rw [hs] at h
    apply hg
    exact ⟨k.val * (k.val⁻¹ * g * θ l.val), ⟨_, k.property, _, interior_subset h, rfl⟩,
      (θ l.val)⁻¹, by rw [Set.mem_inv, inv_inv]; exact ⟨_, l.property, rfl⟩, by simp [mul_assoc]⟩
  · intro g hg
    have hone (k l : K) : φ (k.val⁻¹ * g * θ l.val) = 1 :=
      (he _).mp ⟨_, ⟨k.val⁻¹, by simp, g, hg, rfl⟩, _, ⟨_, l.property, rfl⟩, rfl⟩
    simp [b, a, hone, ν]
  · intro k l g
    unfold b
    rw [← integral_mul_left_eq_self (μ := ν) (fun q : K => a (q.val⁻¹ * g)) k]
    apply integral_congr_ae (ae_of_all _ fun i => ?_)
    unfold a
    rw [← integral_mul_left_eq_self (μ := ν)
      (fun j : K => φ ((k * i).val⁻¹ * g * θ j.val)) l]
    simp only [Subgroup.coe_mul, mul_inv_rev, map_mul, mul_assoc]

private theorem normalized (θ : G ≃ₜ* G) (hc : C ≤ Subgroup.center G)
    (hC : IsClosed (C : Set G)) {F : G → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    {S : Set G} (hS : IsCompact S) (hsub : Function.support F ⊆ (C : Set G) * S) :
    ∃ m : G → ℂ, (m * F) ∈ GlobalTestFunction R ∧
      (∀ (k l : K) g, m (k.val⁻¹ * g * θ l.val) = m g) ∧
      ∀ g, F g ≠ 0 → (∫ c : C, m (c.val * g) ∂μ) = 1 := by
  obtain ⟨b, hb, hn, he, hi⟩ := bump (R := R) θ hS
  let a (g : G) : ℂ := b g
  let d (g : G) : ℂ := ∫ c : C, a (c.val * g) ∂μ
  have ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a := hb.1
  have hd : ContMDiff I 𝓘(ℝ, ℂ) ∞ d := by
    simpa only [MonoidHom.one_apply, one_mul] using
      smooth_integral μ 1 hC (show Continuous (1 : C →* ℂ) from continuous_const) hb
  have hdc (c : C) (g : G) : d (c.val * g) = d g := by
    unfold d
    rw [← integral_mul_left_eq_self (μ := μ) (fun z : C => a (z.val * g)) c]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [← mul_assoc, commute hc z, Subgroup.coe_mul]
  have hdpos (g : G) (hg : g ∈ (C : Set G) * S) : d g ≠ 0 := by
    obtain ⟨c, hc', y, hy, rfl⟩ := hg
    rw [hdc ⟨c, hc'⟩]
    have hb' : Continuous b := by
      simpa only [Function.comp_def, a, Complex.ofReal_re] using
        Complex.continuous_re.comp ha.continuous
    have ht : HasCompactSupport b := by
      simpa only [Function.comp_def, a, Complex.ofReal_re] using
        (show HasCompactSupport a from hb.2).comp_left Complex.zero_re
    have hyc : Continuous (fun z : C => b (z.val * y)) :=
      hb'.comp (continuous_subtype_val.mul continuous_const)
    have hyk : HasCompactSupport (fun z : C => b (z.val * y)) := by
      have h := ht.comp_homeomorph (Homeomorph.mulRight y)
      apply HasCompactSupport.intro (hC.isClosedEmbedding_subtypeVal.isCompact_preimage h)
      intro z hz
      have hz' := image_eq_zero_of_notMem_tsupport
        (show z.val ∉ tsupport (b ∘ Homeomorph.mulRight y) from hz)
      exact hz'
    have hp := integral_pos_of_integrable_nonneg_nonzero hyc
      (hyc.integrable_of_hasCompactSupport hyk) (fun z => hn _) (x := 1)
      (by simp [he y hy]) (μ := μ)
    simpa only [d, a, integral_complex_ofReal, Complex.ofReal_ne_zero] using hp.ne'
  let m (g : G) := a g * (d g)⁻¹
  refine ⟨m, ⟨?_, ((show HasCompactSupport a from hb.2).mul_right
    (f' := fun g => (d g)⁻¹)).mul_right⟩, ?_, ?_⟩
  · intro g
    by_cases hg : g ∈ (C : Set G) * S
    · have hdi := (contDiffAt_inv (𝕜 := ℝ) (n := ∞) (hdpos g hg)).comp_contMDiffAt (hd g)
      have hm : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ m g :=
        contDiff_mul.comp_contMDiffAt ((ha g).prodMk_space hdi)
      exact contDiff_mul.comp_contMDiffAt (hm.prodMk_space (hF g))
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(hC.mul_right_of_isCompact hS).isOpen_compl.mem_nhds hg] with x hx
      have hz : F x = 0 := by_contra fun h => hx (hsub h)
      simp [hz]
  · intro k l g
    have heq : d (k.val⁻¹ * g * θ l.val) = d g := by
      unfold d
      apply integral_congr_ae (ae_of_all _ fun c => ?_)
      rw [← mul_assoc, ← mul_assoc, commute hc c k.val⁻¹, mul_assoc k.val⁻¹ c.val]
      exact congrArg Complex.ofReal (hi k l (c.val * g))
    simp only [m, a, heq, hi]
  · intro g hg
    simp only [m, hdc, integral_mul_const]
    exact mul_inv_cancel₀ (hdpos g (hsub hg))

omit [T2Space G] [TopologicalSpace X] in
private theorem of_chart (f : X → ℂ)
    (h : (fun g => f (B.left g δ)) ∈ GlobalTestFunction R) :
    f ∈ OmegaRepresentation.tests R B := by
  let := R.lieGroup ∞
  intro x
  obtain ⟨a, rfl⟩ := (B.left_bijective δ).surjective x
  change (fun g => f (B.left g (B.left a δ))) ∈ GlobalTestFunction R
  simp_rw [← B.mul_left]
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => f (B.left g δ)) := h.1
  exact ⟨hs.comp (contMDiff_id.mul contMDiff_const),
    h.2.comp_homeomorph (Homeomorph.mulRight a)⟩

theorem lift (hB : B.IsTopological) (hc : C ≤ Subgroup.center G)
    (hC : IsClosed (C : Set G)) (hχ : Continuous χ) (F : centralSpace R B δ C χ) :
    let A := Tests.smooth R B hB δ
    ∃ f : OmegaRepresentation.tests R B, average μ χ hc hC hχ f = F ∧
      ∀ Ω : Set (KType K),
        (F.val ∈ typeSum A.left Ω → f.val ∈ typeSum A.left Ω) ∧
        (F.val ∈ typeSum A.right Ω → f.val ∈ typeSum A.right Ω) := by
  intro A
  obtain ⟨S, hS, hsub⟩ := F.property.2.2
  obtain ⟨m, hm, hi, hn⟩ := normalized (R := R) μ (B.continuousAd hB δ) hc hC
    F.property.1 hS hsub
  let w (x : X) := m ((B.chart δ).symm x)
  have hw (g : G) : w (B.left g δ) = m g := congrArg m ((B.chart δ).symm_apply_apply g)
  have hf : w * F.val ∈ OmegaRepresentation.tests R B := by
    apply of_chart (δ := δ)
    simp only [Pi.mul_apply, hw]
    exact hm
  refine ⟨⟨_, hf⟩, ?_, fun Ω => ?_⟩
  · apply Subtype.ext
    funext x
    obtain ⟨g, rfl⟩ := (B.left_bijective δ).surjective x
    change (∫ c : C, χ c * (w (B.left c.val (B.left g δ)) *
      F.val (B.left c.val (B.left g δ))) ∂μ) = F.val (B.left g δ)
    simp_rw [mul_left_comm (χ _) (w _), F.property.2.1, integral_mul_const,
      ← B.mul_left, hw]
    by_cases h : F.val (B.left g δ) = 0
    · rw [h, mul_zero]
    · rw [hn g h, one_mul]
  · have hinv (k l : K) (x : X) :
        w (B.right (B.left k.val⁻¹ x) l.val) = w x := by
      obtain ⟨g, rfl⟩ := (B.left_bijective δ).surjective x
      change w (B.right (B.left k.val⁻¹ (B.left g δ)) l.val) = w (B.left g δ)
      rw [← B.mul_left, B.commute, B.right_eq_left_ad, ← B.mul_left, hw, hw]
      exact hi k l g
    have right_invariant (l : K) (y : X) : w (B.right y l.val) = w y := by
      simpa only [Subgroup.coe_one, inv_one, B.one_left] using hinv 1 l y
    let D : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mul ℂ _ w
    let L : A.left.IntertwiningMap A.left :=
      { toLinearMap := D
        isIntertwining' := fun k => LinearMap.ext fun u => funext fun x => by
          change w x * u (B.left k.val⁻¹ x) =
            w (B.left k.val⁻¹ x) * u (B.left k.val⁻¹ x)
          rw [show w (B.left k.val⁻¹ x) = w x by
            simpa only [Subgroup.coe_one, B.right_one] using hinv k 1 x] }
    let T : A.right.IntertwiningMap A.right :=
      { toLinearMap := D
        isIntertwining' := fun k => LinearMap.ext fun u => funext fun x => by
          change w x * u (B.right x k.val) =
            w (B.right x k.val) * u (B.right x k.val)
          exact congrArg (fun z => z * u (B.right x k.val)) (right_invariant k x).symm }
    exact ⟨fun h => map_typeSum L h, fun h => map_typeSum T h⟩

end Central

theorem centralTests : CentralTestsStatement.{p,u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ R X _ B hB δ C _ _ μ _ χ hc hC hχ A D
  refine ⟨Central.average μ χ hc hC hχ, fun _ _ => rfl,
    Central.average_types μ χ hB δ hc hC hχ, fun F => ?_⟩
  obtain ⟨f, hf, ht⟩ := Central.lift μ χ hB hc hC hχ (R := R) (δ := δ) F
  refine ⟨f, hf, fun Ω => ?_⟩
  have hh := Central.average_types μ χ hB δ hc hC hχ f Ω
  dsimp only at hh
  rw [hf] at hh
  exact ⟨⟨hh.1, (ht Ω).1⟩, ⟨hh.2, (ht Ω).2⟩⟩

end Langlands.Endoscopy.Archimedean.CompactTransfer
