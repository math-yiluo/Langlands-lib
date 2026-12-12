import Langlands.Analysis.CompactOrbitReproduction
import Langlands.Representation.RealReductive.CartanShellDecay
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionSmoothing
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.ParabolicSphericalInductionProof
import Langlands.Representation.RealReductive.SphericalXiInversion
import Langlands.Representation.RealReductive.TemperedLpXiReduction
import Langlands.Representation.RealReductive.UnitaryInductionTemperedStatement
import Langlands.Representation.RealReductive.ZeroReductiveInnerType

/-! # Temperedness of normalized unitary parabolic induction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Pointwise TensorProduct _root_.Topology

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private theorem compactOrbitReproduction_of_measurableSpace_eq
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {L : Subgroup G} [CompactSpace L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (m : MeasurableSpace L) (hm : m = Subtype.instMeasurableSpace)
    (μ : @Measure L m) [@IsFiniteMeasure L m μ] [@Measure.IsOpenPosMeasure L _ m μ]
    (F : C(L, E)) (hF : FiniteDimensional ℂ (Submodule.span ℂ (Set.range F))) (l : L) :
    ∃ a : C(L, ℂ), (letI : MeasurableSpace L := m; ∫ k, a k • F k ∂μ) = F l := by
  subst m
  exact Langlands.Analysis.compactOrbitReproduction (K := L) (E := E) μ F hF l

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "K" => R.maximalCompact
local notation "dk" => R.maximalCompactHaar
local notation "H" => P.normalizedInductionSpace σ ν
local notation "π" => (P.normalizedInduction σ ν)
local notation "ρ" => (P.normalizedInductionRep σ ν)

private def covariantSections : Submodule ℂ C(K, σ.Space) where
  carrier := {f | P.IsCompactCovariant σ f}
  zero_mem' := fun _ _ _ _ => (map_zero _).symm
  add_mem' {f h} hf hh := fun k m hk hm => by
    change (f + h) (k * ⟨m, hk⟩) = _
    simp only [ContinuousMap.add_apply, map_add, hf k m hk hm, hh k m hk hm]
  smul_mem' c {f} hf := fun k m hk hm => by
    change (c • f) (k * ⟨m, hk⟩) = _
    simp only [ContinuousMap.smul_apply, map_smul, hf k m hk hm]

local notation "S" => P.covariantSections σ

private theorem section_covariant (f : S) : P.IsCompactCovariant σ f.val :=
  f.property

private theorem isClosed_covariantSections : IsClosed (S : Set C(K, σ.Space)) := by
  rw [show (S : Set C(K, σ.Space)) =
    ⋂ (k : K) (m : G) (hk : m ∈ K) (hm : m ∈ P.zeroLeviSubgroup),
      {f : C(K, σ.Space) | f (k * ⟨m, hk⟩) = σ.action ⟨m, hm⟩⁻¹ (f k)} by
        ext f; simp [covariantSections, IsCompactCovariant]]
  exact isClosed_iInter fun k => isClosed_iInter fun m =>
    isClosed_iInter fun hk => isClosed_iInter fun hm =>
      isClosed_eq (ContinuousMap.evalCLM ℂ (k * ⟨m, hk⟩)).continuous
        ((σ.action ⟨m, hm⟩⁻¹).continuous.comp (ContinuousMap.evalCLM ℂ k).continuous)

private instance : CompleteSpace S :=
  (P.isClosed_covariantSections σ).isComplete.completeSpace_coe

private def sectionToInduced : S →L[ℂ] H :=
  ((ContinuousMap.toLp 2 dk ℂ).comp (Submodule.subtypeL S)).codRestrict H
    (fun f => P.toLp_mem_normalizedInductionSpace σ ν (P.section_covariant σ f))

private theorem sectionToInduced_injective : Function.Injective (P.sectionToInduced σ ν) := by
  intro f h he
  have hLp : ContinuousMap.toLp 2 dk ℂ f.val = ContinuousMap.toLp 2 dk ℂ h.val :=
    congrArg Subtype.val he
  have hae : (f.val : K → σ.Space) =ᵐ[dk] h.val := by
    have hh := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dk h.val
    rw [← hLp] at hh
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dk f.val).symm.trans hh
  exact Subtype.ext (ContinuousMap.ext (congrFun
    ((f.val.continuous.ae_eq_iff_eq dk h.val.continuous).mp hae)))

private def smoothSections : P.normalizedInductionSmooth σ ν →ₗ[ℂ] S :=
  (P.normalizedInductionCompactRestriction σ ν).codRestrict S (fun F k m hk hm => by
    let s : P.inducingSubgroup := ⟨m, P.leviSubgroup_le_inducingSubgroup hm.1⟩
    have h := P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property (k : G) s
    rw [P.inducingRep_of_mem σ ν (show (s⁻¹ : P.inducingSubgroup) ∈
      (Subtype.val ⁻¹' (P.zeroLeviSubgroup : Set G)) from P.zeroLeviSubgroup.inv_mem hm)] at h
    exact h)

private theorem sectionToInduced_smooth (F : P.normalizedInductionSmooth σ ν) :
    P.sectionToInduced σ ν (P.smoothSections σ ν F) = P.normalizedInductionEmbed σ ν F :=
  rfl

private def sectionEval (k : K) : S →L[ℂ] σ.Space :=
  (ContinuousMap.evalCLM ℂ k).comp (Submodule.subtypeL S)

private def sectionTranslateₗ (g : G) : S →ₗ[ℂ] S where
  toFun f := ⟨⟨fun k => P.compactExtension σ ν f.val (g⁻¹ * (k : G)),
      (P.continuous_compactExtension (ν := ν) (P.section_covariant σ f) f.val.continuous).comp
        (continuous_const.mul continuous_subtype_val)⟩,
    fun k m hk hm => by
      let s : P.inducingSubgroup := ⟨m, P.leviSubgroup_le_inducingSubgroup hm.1⟩
      change P.compactExtension σ ν f.val (g⁻¹ * ((k : G) * (s : G))) = _
      rw [← mul_assoc, P.compactExtension_mul (P.section_covariant σ f),
        P.inducingRep_of_mem σ ν (show ((s⁻¹ : P.inducingSubgroup) : G) ∈ P.zeroLeviSubgroup
          from P.zeroLeviSubgroup.inv_mem hm)]
      rfl⟩
  map_add' f h := Subtype.ext (ContinuousMap.ext fun k => by
    let x := g⁻¹ * (k : G)
    let l := P.compactPart x
    let A := P.inducingRep σ ν (P.inducingPart x)⁻¹
    change A (f.val l + h.val l) = A (f.val l) + A (h.val l)
    exact map_add A _ _)
  map_smul' c f := Subtype.ext (ContinuousMap.ext fun k => by
    let x := g⁻¹ * (k : G)
    change P.inducingRep σ ν (P.inducingPart x)⁻¹ (c • f.val (P.compactPart x)) =
      c • P.inducingRep σ ν (P.inducingPart x)⁻¹ (f.val (P.compactPart x))
    exact map_smul _ _ _)

private def sectionTranslate (g : G) : S →L[ℂ] S :=
  (P.sectionTranslateₗ σ ν g).mkContinuousOfExistsBound (by
    let U : Set G := (K : Set G)⁻¹ * {g} * (K : Set G)
    have hU : IsCompact U := (R.isMaximalCompact.1.inv.mul isCompact_singleton).mul
      R.isMaximalCompact.1
    obtain ⟨B, hB⟩ := P.exists_nnnorm_inducingRep_le σ ν hU
    refine ⟨(B : ℝ), fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_⟩
    let x := g⁻¹ * (k : G)
    let l := P.compactPart x
    let s := P.inducingPart x
    have hls : (l : G) * (s : G) = x := P.compactPart_mul_inducingPart x
    have hs : ((s⁻¹ : P.inducingSubgroup) : G) = (k : G)⁻¹ * g * (l : G) := by
      change (s : G)⁻¹ = _
      calc
        (s : G)⁻¹ = x⁻¹ * (l : G) := by rw [← hls, mul_inv_rev, inv_mul_cancel_right]
        _ = _ := by simp [x, mul_inv_rev]
    have hsU : ((s⁻¹ : P.inducingSubgroup) : G) ∈ U := by
      rw [hs]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr k.property) (mem_singleton g))
        l.property
    have hnorm : ‖P.inducingRep σ ν s⁻¹‖ ≤ (B : ℝ) :=
      NNReal.coe_le_coe.mpr (hB _ hsU)
    change ‖P.inducingRep σ ν s⁻¹ (f.val l)‖ ≤ (B : ℝ) * ‖f.val‖
    exact ((P.inducingRep σ ν s⁻¹).le_of_opNorm_le hnorm _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) B.coe_nonneg))

private theorem sectionTranslate_apply (g : G) (f : S) (k : K) :
    (P.sectionTranslate σ ν g f).val k = P.compactExtension σ ν f.val (g⁻¹ * (k : G)) :=
  rfl

private theorem sectionTranslate_one (f : S) : P.sectionTranslate σ ν 1 f = f := by
  apply Subtype.ext
  ext k
  rw [P.sectionTranslate_apply, inv_one, one_mul,
    P.compactExtension_apply_compact (P.section_covariant σ f)]

private theorem sectionTranslate_compact (l : K) (f : S) (k : K) :
    (P.sectionTranslate σ ν (l : G) f).val k = f.val (l⁻¹ * k) :=
  P.compactExtension_apply_compact (P.section_covariant σ f) (l⁻¹ * k)

private theorem continuous_sectionOrbit (f : S) :
    Continuous (fun g : G => P.sectionTranslate σ ν g f) := by
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (P.continuous_compactExtension (ν := ν) (P.section_covariant σ f) f.val.continuous).comp
    (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd))

private theorem sectionTranslate_smooth (g : G) (F : P.normalizedInductionSmooth σ ν) :
    P.sectionTranslate σ ν g (P.smoothSections σ ν F) =
      P.smoothSections σ ν (P.normalizedInductionTranslation σ ν g F) := by
  apply Subtype.ext
  ext k
  rw [P.sectionTranslate_apply]
  let x := g⁻¹ * (k : G)
  change P.inducingRep σ ν (P.inducingPart x)⁻¹ (F.val (P.compactPart x)) = F.val x
  conv_rhs => rw [← P.compactPart_mul_inducingPart x]
  exact (P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property _ _).symm

private theorem integrable_averageSection (a : C(K, ℂ)) (f : S) :
    Integrable (fun k : K => a k • P.sectionTranslate σ ν (k : G) f) dk :=
  Continuous.integrable_of_hasCompactSupport
    (a.continuous.smul ((P.continuous_sectionOrbit σ ν f).comp continuous_subtype_val))
    (HasCompactSupport.of_compactSpace _)

private def averageSection (a : C(K, ℂ)) : S →ₗ[ℂ] S where
  toFun f := ∫ k : K, a k • P.sectionTranslate σ ν (k : G) f ∂dk
  map_add' f h := by
    simp only [map_add, smul_add]
    exact integral_add (P.integrable_averageSection σ ν a f) (P.integrable_averageSection σ ν a h)
  map_smul' c f := by
    simp only [map_smul, smul_comm (a _) c, integral_smul, RingHom.id_apply]

private theorem integral_norm_section_le (f : C(K, σ.Space)) :
    ∫ k, ‖f k‖ ∂dk ≤ ‖ContinuousMap.toLp 2 dk ℂ f‖ := by
  have hf1 : MemLp f 1 dk := f.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf2 : MemLp f 2 dk := f.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := (f : K → σ.Space)) (μ := dk)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h1 := ENNReal.toReal_mono hf2.eLpNorm_ne_top h
  have h2 : hf2.toLp f = ContinuousMap.toLp 2 dk ℂ f :=
    Lp.ext (hf2.coeFn_toLp.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dk f).symm)
  have hnorm : ‖hf1.toLp f‖ ≤ ‖hf2.toLp f‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact h1
  have hnorm' : (fun k => ‖hf1.toLp f k‖) =ᵐ[dk] fun k => ‖f k‖ :=
    hf1.coeFn_toLp.fun_comp norm
  rwa [L1.norm_eq_integral_norm, integral_congr_ae hnorm', h2] at hnorm

private instance : (dk).IsInvInvariant := by
  let : T2Space G := R.t2Space
  have huniv : (dk).inv univ = 1 := by rw [Measure.inv_apply, Set.inv_univ, measure_univ]
  let : IsFiniteMeasure (dk).inv := ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
  have heq := Measure.isMulLeftInvariant_eq_smul (dk).inv dk
  have hmass := congrArg (fun m : Measure K => m univ) heq
  simp only [huniv, Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    at hmass
  have hc : Measure.haarScalarFactor (dk).inv dk = 1 :=
    ENNReal.coe_injective (by simpa only [ENNReal.coe_one] using hmass.symm)
  exact ⟨by rw [heq, hc, one_smul]⟩

private theorem norm_averageSection_le (a : C(K, ℂ)) (f : S) :
    ‖P.averageSection σ ν a f‖ ≤ ‖a‖ * ‖P.sectionToInduced σ ν f‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
  change ‖P.sectionEval σ k (∫ l : K, a l • P.sectionTranslate σ ν (l : G) f ∂dk)‖ ≤ _
  rw [← (P.sectionEval σ k).integral_comp_comm (P.integrable_averageSection σ ν a f)]
  have hnorm : Integrable (fun l : K => ‖f.val (l⁻¹ * k)‖) dk :=
    Continuous.integrable_of_hasCompactSupport
      (f.val.continuous.comp (continuous_inv.mul continuous_const)).norm
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ l : K, ‖P.sectionEval σ k (a l • P.sectionTranslate σ ν (l : G) f)‖ ∂dk :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ l : K, ‖a‖ * ‖f.val (l⁻¹ * k)‖ ∂dk := by
      apply integral_mono ((P.sectionEval σ k).integrable_comp
        (P.integrable_averageSection σ ν a f)).norm (hnorm.const_mul _)
      intro l
      change ‖P.sectionEval σ k (a l • P.sectionTranslate σ ν (l : G) f)‖ ≤ _
      rw [map_smul, norm_smul]
      change ‖a l‖ * ‖(P.sectionTranslate σ ν (l : G) f).val k‖ ≤ _
      rw [P.sectionTranslate_compact]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm a l) (norm_nonneg _)
    _ = ‖a‖ * ∫ l : K, ‖f.val l‖ ∂dk := by
      rw [integral_const_mul]
      congr 1
      calc
        (∫ l : K, ‖f.val (l⁻¹ * k)‖ ∂dk) = ∫ l : K, ‖f.val (l * k)‖ ∂dk :=
          integral_inv_eq_self (fun l : K => ‖f.val (l * k)‖) dk
        _ = _ := integral_mul_right_eq_self (fun l : K => ‖f.val l‖) k
    _ ≤ _ := mul_le_mul_of_nonneg_left (P.integral_norm_section_le σ f.val) (norm_nonneg _)

private def averageToSection (a : C(K, ℂ)) : H →L[ℂ] S :=
  ((P.averageSection σ ν a).comp (P.smoothSections σ ν)).extendOfNorm
    (P.normalizedInductionEmbed σ ν)

private theorem averageToSection_embed (a : C(K, ℂ)) (F : P.normalizedInductionSmooth σ ν) :
    P.averageToSection σ ν a (P.normalizedInductionEmbed σ ν F) =
      P.averageSection σ ν a (P.smoothSections σ ν F) := by
  apply LinearMap.extendOfNorm_eq (P.denseRange_normalizedInductionEmbed σ ν)
  refine ⟨‖a‖, fun F => ?_⟩
  exact (P.sectionToInduced_smooth σ ν F) ▸ P.norm_averageSection_le σ ν a (P.smoothSections σ ν F)

private theorem continuous_inducedOrbit (v : H) :
    Continuous (fun k : K => ρ (k : G) v) := by
  have hJoint : Continuous (fun p : G × H => ρ p.1 p.2) :=
    P.isContinuousRepresentation_normalizedInductionRep σ ν
  have hInput : Continuous (fun k : K => ((k : G), v)) :=
    continuous_subtype_val.prodMk continuous_const
  exact Continuous.comp (g := fun p : G × H => ρ p.1 p.2)
    (f := fun k : K => ((k : G), v)) hJoint hInput

private theorem integrable_averageInduced (a : C(K, ℂ)) (v : H) :
    Integrable (fun k : K => a k • ρ (k : G) v) dk :=
  Continuous.integrable_of_hasCompactSupport
    (a.continuous.smul (P.continuous_inducedOrbit σ ν v))
    (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 400000 in
private theorem continuous_averageInduced (a : C(K, ℂ)) :
    Continuous (fun v : H => ∫ k : K, a k • ρ (k : G) v ∂dk) := by
  obtain ⟨B, _, hbound⟩ := P.exists_opNorm_normalizedInductionRep_le σ ν R.isMaximalCompact.1
  refine (LipschitzWith.of_dist_le' («K» := ‖a‖ * B) ?_).continuous
  intro v w
  simp only [dist_eq_norm, ← integral_sub (P.integrable_averageInduced σ ν a v)
    (P.integrable_averageInduced σ ν a w)]
  have hnorm (k : K) :
      ‖a k • ρ (k : G) v - a k • ρ (k : G) w‖ ≤ ‖a‖ * B * ‖v - w‖ := by
    rw [← smul_sub (a k) (ρ (k : G) v) (ρ (k : G) w),
      ← (ρ (k : G)).map_sub v w, norm_smul, mul_assoc]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm a k)
      ((ρ (k : G)).le_of_opNorm_le (hbound k k.property) _)
      (norm_nonneg _) (norm_nonneg _)
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (ae_of_all dk hnorm))

set_option maxHeartbeats 600000 in
private theorem sectionToInduced_translate_average (a : C(K, ℂ)) (g : G) (v : H) :
    P.sectionToInduced σ ν (P.sectionTranslate σ ν g (P.averageToSection σ ν a v)) =
      ρ g (∫ k : K, a k • ρ (k : G) v ∂dk) := by
  let lhs : H → H := fun v =>
    P.sectionToInduced σ ν (P.sectionTranslate σ ν g (P.averageToSection σ ν a v))
  let rhs : H → H := fun v => ρ g (∫ k : K, a k • ρ (k : G) v ∂dk)
  change lhs v = rhs v
  have heq : lhs = rhs := by
    refine (P.denseRange_normalizedInductionEmbed σ ν).equalizer ?_ ?_ ?_
    · exact (P.sectionToInduced σ ν).continuous.comp
        ((P.sectionTranslate σ ν g).continuous.comp (P.averageToSection σ ν a).continuous)
    · exact (ρ g).continuous.comp (P.continuous_averageInduced σ ν a)
    · funext F
      change P.sectionToInduced σ ν (P.sectionTranslate σ ν g
        (P.averageToSection σ ν a (P.normalizedInductionEmbed σ ν F))) =
          ρ g (∫ k : K, a k • ρ (k : G) (P.normalizedInductionEmbed σ ν F) ∂dk)
      rw [P.averageToSection_embed]
      let f := P.smoothSections σ ν F
      have hint := P.integrable_averageSection σ ν a f
      let T := (P.sectionToInduced σ ν).comp (P.sectionTranslate σ ν g)
      change T (∫ k : K, a k • P.sectionTranslate σ ν (k : G) f ∂dk) = _
      rw [← T.integral_comp_comm hint]
      have hπ := P.integrable_averageInduced σ ν a (P.normalizedInductionEmbed σ ν F)
      rw [← (ρ g).integral_comp_comm hπ]
      apply integral_congr_ae
      filter_upwards with k
      change T (a k • P.sectionTranslate σ ν (k : G) f) =
        ρ g (a k • ρ (k : G) (P.normalizedInductionEmbed σ ν F))
      rw [T.map_smul, (ρ g).map_smul]
      change a k • P.sectionToInduced σ ν
        (P.sectionTranslate σ ν g (P.sectionTranslate σ ν (k : G) (P.smoothSections σ ν F))) = _
      rw [P.sectionTranslate_smooth, P.sectionTranslate_smooth, P.sectionToInduced_smooth,
        P.normalizedInductionRep_embed, P.normalizedInductionRep_embed]
  exact congrFun heq v

set_option maxHeartbeats 800000 in
private theorem exists_section_of_kFinite {v : H}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation ρ) K) :
    ∃ f : S, ∀ g : G, P.sectionToInduced σ ν (P.sectionTranslate σ ν g f) = ρ g v := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let F : C(K, H) := ⟨fun k => ρ (k : G) v,
    P.continuous_inducedOrbit σ ν v⟩
  have hF : FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) :=
    (Langlands.Archimedean.mem_kFiniteVectors_iff
      (Langlands.Archimedean.linearRepresentation ρ) K v).mp hv
  obtain ⟨a, ha⟩ := compactOrbitReproduction_of_measurableSpace_eq
    R.maximalCompactMeasurableSpace borel_comap dk F hF 1
  change (∫ k : K, a k • F k ∂dk) = F 1 at ha
  have h : (∫ k : K, a k • ρ (k : G) v ∂dk) = v := by
    change (∫ k : K, a k • F k ∂dk) = v
    refine ha.trans ?_
    change ρ (1 : G) v = v
    rw [map_one, one_apply_eq_self]
  exact ⟨P.averageToSection σ ν a v, fun g => (P.sectionToInduced_translate_average σ ν a g v).trans
    (congrArg (ρ g) h)⟩

private theorem finiteDimensional_span_sectionValues {v : H}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation ρ) K)
    {f : S} (hf : ∀ g : G, P.sectionToInduced σ ν (P.sectionTranslate σ ν g f) = ρ g v) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f.val)) := by
  let W := Submodule.span ℂ (Set.range fun k : K => P.sectionTranslate σ ν (k : G) f)
  let V := Submodule.span ℂ (Set.range fun k : K => ρ (k : G) v)
  let B := (P.sectionToInduced σ ν).toLinearMap
  have hmap : W.map B = V := by
    rw [show W = Submodule.span ℂ (Set.range fun k : K =>
      P.sectionTranslate σ ν (k : G) f) from rfl, Submodule.map_span, ← Set.range_comp]
    have heq : (B ∘ fun k : K => P.sectionTranslate σ ν (k : G) f) =
        fun k : K => ρ (k : G) v := funext fun k => hf (k : G)
    rw [heq]
  let : FiniteDimensional ℂ V :=
    (Langlands.Archimedean.mem_kFiniteVectors_iff
      (Langlands.Archimedean.linearRepresentation ρ) K v).mp hv
  let : FiniteDimensional ℂ (W.map B) := by rw [hmap]; infer_instance
  let e : W →ₗ[ℂ] W.map B := B.submoduleMap W
  have he : Function.Injective e := by
    intro x y heq
    apply Subtype.ext
    exact P.sectionToInduced_injective σ ν (congrArg (fun z : W.map B => (z : H)) heq)
  let : FiniteDimensional ℂ W := FiniteDimensional.of_injective (V₂ := ↥(W.map B)) e he
  apply Submodule.finiteDimensional_of_le
    (S₂ := W.map (P.sectionEval σ 1).toLinearMap)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨P.sectionTranslate σ ν ((k⁻¹ : K) : G) f,
    Submodule.subset_span (Set.mem_range_self k⁻¹), ?_⟩
  change (P.sectionTranslate σ ν ((k⁻¹ : K) : G) f).val 1 = f.val k
  rw [P.sectionTranslate_compact, inv_inv, mul_one]

private theorem sectionValue_kFinite (f : S)
    (hF : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f.val))) (k : K) :
    f.val k ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation σ.action) P.zeroLevi.maximalCompact := by
  refine (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mpr ?_
  let := hF
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range f.val))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, rfl⟩
  have hl : ((l : P.zeroLeviSubgroup) : G) ∈ K :=
    (congrArg (fun J : Subgroup P.zeroLeviSubgroup => (l : P.zeroLeviSubgroup) ∈ J)
      P.zeroLevi_maximalCompact).mp l.property
  let m := (l : P.zeroLeviSubgroup)⁻¹
  have hm : (m : G) ∈ K := R.maximalCompact.inv_mem hl
  refine Submodule.subset_span ⟨k * ⟨m, hm⟩, ?_⟩
  have hc := P.section_covariant σ f k m hm m.property
  change f.val (k * ⟨m, hm⟩) = σ.action m⁻¹ (f.val k) at hc
  change f.val (k * ⟨m, hm⟩) = σ.action (l : P.zeroLeviSubgroup) (f.val k)
  simpa only [m, inv_inv] using hc

private theorem sectionCoefficients_le {d : P.zeroLevi.IwasawaCoordinates}
    (hcoeff : ∀ v ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation σ.action) P.zeroLevi.maximalCompact,
      ∀ w ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation σ.action) P.zeroLevi.maximalCompact,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ m : P.zeroLeviSubgroup,
          ‖⟪v, σ.action m w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d m)
    {f h : S} (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f.val)))
    (hh : FiniteDimensional ℂ (Submodule.span ℂ (Set.range h.val))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : K) (m : P.zeroLeviSubgroup),
      ‖⟪f.val k, σ.action m (h.val l)⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d m := by
  let U := Submodule.span ℂ (Set.range f.val)
  let V := Submodule.span ℂ (Set.range h.val)
  let : FiniteDimensional ℂ U := hf
  let : FiniteDimensional ℂ V := hh
  let b := stdOrthonormalBasis ℂ U
  let c := stdOrthonormalBasis ℂ V
  let W := Langlands.Archimedean.kFiniteVectors
    (Langlands.Archimedean.linearRepresentation σ.action) P.zeroLevi.maximalCompact
  have hU : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact P.sectionValue_kFinite σ f hf k)
  have hV : V ≤ W := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact P.sectionValue_kFinite σ h hh k)
  have hBasis (i : Fin (Module.finrank ℂ U)) (j : Fin (Module.finrank ℂ V)) :=
    hcoeff (b i) (hU (b i).property) (c j) (hV (c j).property)
  choose A hA₀ hA using hBasis
  refine ⟨(∑ j, ∑ i, ‖f.val‖ * ‖h.val‖ * A i j),
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hA₀ i j), ?_⟩
  intro k l m
  let x : U := ⟨f.val k, Submodule.subset_span (Set.mem_range_self k)⟩
  let y : V := ⟨h.val l, Submodule.subset_span (Set.mem_range_self l)⟩
  have hx : f.val k = ∑ i, b.repr x i • (b i : σ.Space) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg (fun z : U => (z : σ.Space)) (b.sum_repr x).symm
  have hy : h.val l = ∑ j, c.repr y j • (c j : σ.Space) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg (fun z : V => (z : σ.Space)) (c.sum_repr y).symm
  rw [hx, hy]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc,
    mul_comm ‖c.repr y j‖ ‖b.repr x i‖, mul_assoc (‖f.val‖ * ‖h.val‖)]
  have hxi : ‖b.repr x i‖ ≤ ‖f.val‖ := by
    rw [b.repr_apply_apply]
    refine (norm_inner_le_norm (b i) x).trans ?_
    rw [b.orthonormal.norm_eq_one, one_mul]
    exact ContinuousMap.norm_coe_le_norm f.val k
  have hyj : ‖c.repr y j‖ ≤ ‖h.val‖ := by
    rw [c.repr_apply_apply]
    refine (norm_inner_le_norm (c j) y).trans ?_
    rw [c.orthonormal.norm_eq_one, one_mul]
    exact ContinuousMap.norm_coe_le_norm h.val l
  exact mul_le_mul (mul_le_mul hxi hyj (norm_nonneg _) (norm_nonneg _)) (hA i j m)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

local notation "KM" => P.zeroLevi.maximalCompact
local notation "dm" => HarishChandraSchwartz.normalizedHaar KM

private def averageLeviWeight (d : R.IwasawaCoordinates) (x : G) : ℝ :=
  ∫ j : KM, d.iwasawaWeight (((j : P.zeroLeviSubgroup) : G) * x) ∂dm

private theorem continuous_averageLeviWeight (d : R.IwasawaCoordinates) :
    Continuous (P.averageLeviWeight d) := by
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  have hJoint : Continuous (fun p : G × KM =>
      d.iwasawaWeight (((p.2 : P.zeroLeviSubgroup) : G) * p.1)) :=
    d.continuous_iwasawaWeight.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_fst)
  change Continuous (fun x : G => ∫ j : KM, d.iwasawaWeight
    (((j : P.zeroLeviSubgroup) : G) * x) ∂dm)
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := dm) (s := Set.univ) hJoint isCompact_univ

private theorem integral_averageLeviWeight (d : R.IwasawaCoordinates) (g : G) :
    (∫ k : K, P.averageLeviWeight d ((k : G)⁻¹ * g) ∂dk) =
      RealReductiveGroup.sphericalXi d g := by
  let F (k : K) (j : KM) := d.iwasawaWeight (((j : P.zeroLeviSubgroup) : G) * ((k : G)⁻¹ * g))
  have hF : Continuous (Function.uncurry F) := by
    exact d.continuous_iwasawaWeight.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_subtype_val.comp continuous_fst).inv.mul_const g))
  change (∫ k, ∫ j, F k j ∂dm ∂dk) = _
  rw [integral_integral_swap (hF.integrable_of_hasCompactSupport
    (μ := (dk).prod dm) (HasCompactSupport.of_compactSpace _))]
  have hXi (j : KM) : (∫ k : K, F k j ∂dk) = RealReductiveGroup.sphericalXi d g := by
    let jK : K := ⟨(j : P.zeroLeviSubgroup), (congrArg
      (fun L : Subgroup P.zeroLeviSubgroup => (j : P.zeroLeviSubgroup) ∈ L)
        P.zeroLevi_maximalCompact).mp j.property⟩
    let φ (k : K) := d.iwasawaWeight ((k : G) * g)
    calc
      (∫ k : K, F k j ∂dk) = ∫ k : K, φ (jK * k⁻¹) ∂dk := by
        simp only [F, φ, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, jK]
      _ = ∫ k : K, φ (jK * k) ∂dk := integral_inv_eq_self (fun k : K => φ (jK * k)) dk
      _ = ∫ k : K, φ k ∂dk := integral_mul_left_eq_self φ jK
      _ = _ := rfl
  simp only [hXi, integral_const, probReal_univ, one_smul]

private theorem exists_levi_exp_nilradical_mul_compact (x : G) :
    ∃ (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : P.nilradicalSubgroup) (l : K),
      (m : G) * R.exp ⟨X, P.splitPart_le X.2⟩ * (n : G) * (l : G) = x := by
  obtain ⟨k, s, hks⟩ := P.exists_compact_mul_inducing x⁻¹
  obtain ⟨z, hz, n, hn, hzn⟩ := P.exists_eq_mul_of_mem_inducingSubgroup (s⁻¹).property
  let z' : P.leviSubgroup := ⟨z, hz⟩
  let X := P.splitCoord z'
  refine ⟨P.zeroLeviPart z', X, ⟨n, hn⟩, k⁻¹, ?_⟩
  rw [← P.coe_splitPartExp, P.zeroLeviPart_mul_splitPartExp z', hzn, Subgroup.coe_inv,
    Subgroup.coe_inv, ← mul_inv_rev, hks, inv_inv]

private theorem inducingRep_mul_exp_mul (m : P.zeroLeviSubgroup) (X : P.splitPart)
    (n : P.nilradicalSubgroup) :
    P.inducingRep σ ν ⟨_, P.mul_exp_mul_mem_inducingSubgroup m.property X n.property⟩ =
      Complex.exp (ν X + (P.rho X : ℂ)) • σ.action m := by
  let z : P.leviSubgroup := ⟨m, m.property.1⟩
  let s : P.inducingSubgroup := ⟨_, P.mul_exp_mul_mem_inducingSubgroup m.property X n.property⟩
  have hL : P.inducingLevi s = z * P.splitPartExp X :=
    Subtype.ext (P.inducingLevi_eq (z * P.splitPartExp X).property n.property
      (by rw [Subgroup.coe_mul, P.coe_splitPartExp]))
  have hm : P.zeroLeviPart (z * P.splitPartExp X) = m :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp_of_mem m.property X)
  change P.inducingRep σ ν s = _
  rw [P.inducingRep_apply, hL, P.splitCoord_mul_splitPartExp m.property, hm]

private theorem sectionTranslate_of_levi_exp_nilradical_mul_compact
    (f : S) (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : P.nilradicalSubgroup)
    {k l : K} {g : G}
    (h : (m : G) * R.exp ⟨X, P.splitPart_le X.2⟩ * (n : G) * (l : G) = (k : G)⁻¹ * g) :
    (P.sectionTranslate σ ν g f).val k =
      Complex.exp (ν X + (P.rho X : ℂ)) • σ.action m (f.val l⁻¹) := by
  let s : P.inducingSubgroup := ⟨_, P.mul_exp_mul_mem_inducingSubgroup m.property X n.property⟩
  have hs : (s : G) * (l : G) = (k : G)⁻¹ * g := h
  have hinv : ((l⁻¹ : K) : G) * ((s⁻¹ : P.inducingSubgroup) : G) = g⁻¹ * (k : G) := by
    simpa only [mul_inv_rev, inv_inv, Subgroup.coe_inv] using congrArg Inv.inv hs
  rw [P.sectionTranslate_apply, compactExtension_eq (P.section_covariant σ f) hinv, inv_inv]
  change P.inducingRep σ ν s (f.val l⁻¹) = _
  rw [show P.inducingRep σ ν s = _ from P.inducingRep_mul_exp_mul σ ν m X n]
  rfl

private theorem inner_sectionToInduced (f h : S) :
    ⟪P.sectionToInduced σ ν f, P.sectionToInduced σ ν h⟫_ℂ =
      ∫ k, ⟪f.val k, h.val k⟫_ℂ ∂dk := by
  let F := ContinuousMap.toLp 2 dk ℂ f.val
  let J := ContinuousMap.toLp 2 dk ℂ h.val
  change ⟪F, J⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dk f.val,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dk h.val] with k hf hh
  exact congrArg₂ (inner ℂ) hf hh

private theorem inducedCoefficients_le {dM : P.zeroLevi.IwasawaCoordinates}
    {dG : R.IwasawaCoordinates}
    (hweight : ∀ (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : P.nilradicalSubgroup) (l : K),
      P.averageLeviWeight dG
        ((m : G) * R.exp ⟨X, P.splitPart_le X.2⟩ * (n : G) * (l : G)) =
          Real.exp (P.rho X) * RealReductiveGroup.sphericalXi dM m)
    (hlevi : ∀ a ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation σ.action) KM,
      ∀ b ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation σ.action) KM,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ m : P.zeroLeviSubgroup,
          ‖⟪a, σ.action m b⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi dM m)
    (hν : ∀ X : P.splitPart, (ν X).re = 0)
    {v w : H}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors (Langlands.Archimedean.linearRepresentation ρ) K)
    (hw : w ∈ Langlands.Archimedean.kFiniteVectors (Langlands.Archimedean.linearRepresentation ρ) K) :
    ∃ C : ℝ, ∀ g : G,
      ‖⟪v, ρ g w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi dG g := by
  obtain ⟨f, hf⟩ := P.exists_section_of_kFinite σ ν hv
  obtain ⟨h, hh⟩ := P.exists_section_of_kFinite σ ν hw
  obtain ⟨C, _, hC⟩ := P.sectionCoefficients_le σ hlevi
    (P.finiteDimensional_span_sectionValues σ ν hv hf)
    (P.finiteDimensional_span_sectionValues σ ν hw hh)
  have hf₁ : P.sectionToInduced σ ν f = v := by
    simpa only [P.sectionTranslate_one, map_one, one_apply_eq_self] using hf 1
  refine ⟨C, fun g => ?_⟩
  rw [← hh g, ← hf₁, P.inner_sectionToInduced]
  let h' := P.sectionTranslate σ ν g h
  change ‖∫ k : K, ⟪f.val k, h'.val k⟫_ℂ ∂dk‖ ≤ _
  have hpoint (k : K) : ‖⟪f.val k, h'.val k⟫_ℂ‖ ≤ C * P.averageLeviWeight dG ((k : G)⁻¹ * g) := by
    obtain ⟨m, X, n, l, hl⟩ := P.exists_levi_exp_nilradical_mul_compact ((k : G)⁻¹ * g)
    have hval : h'.val k = Complex.exp (ν X + (P.rho X : ℂ)) • σ.action m (h.val l⁻¹) :=
      P.sectionTranslate_of_levi_exp_nilradical_mul_compact σ ν h m X n hl
    rw [hval, inner_smul_right, norm_mul, Complex.norm_exp, Complex.add_re, hν X,
      Complex.ofReal_re, zero_add, ← hl, hweight]
    calc
      _ ≤ Real.exp (P.rho X) * (C * RealReductiveGroup.sphericalXi dM m) :=
        mul_le_mul_of_nonneg_left (hC k l⁻¹ m) (Real.exp_nonneg _)
      _ = _ := by ring
  have hint : Integrable (fun k : K => ‖⟪f.val k, h'.val k⟫_ℂ‖) dk :=
    (f.val.continuous.inner h'.val.continuous).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint' : Integrable (fun k : K => P.averageLeviWeight dG ((k : G)⁻¹ * g)) dk :=
    Continuous.integrable_of_hasCompactSupport
      ((P.continuous_averageLeviWeight dG).comp (continuous_subtype_val.inv.mul_const g))
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ k : K, ‖⟪f.val k, h'.val k⟫_ℂ‖ ∂dk := norm_integral_le_integral_norm _
    _ ≤ ∫ k : K, C * P.averageLeviWeight dG ((k : G)⁻¹ * g) ∂dk :=
      integral_mono hint (hint'.const_mul C) hpoint
    _ = _ := by rw [integral_const_mul, P.integral_averageLeviWeight]

private theorem mem_zeroGroup_zeroLevi (m : P.zeroLeviSubgroup) : m ∈ P.zeroLevi.zeroGroup := by
  have hm : P.zeroLeviPart ⟨m, m.property.1⟩ = m := Subtype.ext (by
    have h := P.zeroLeviPart_mul_splitPartExp_of_mem (m := ⟨m, m.property.1⟩) m.property 0
    rwa [P.splitPartExp_zero, mul_one] at h)
  rw [P.zeroLevi.mem_zeroGroup]
  intro χ hχ
  have h := m.property.2 (χ.comp P.zeroLeviPart) (hχ.comp P.continuous_zeroLeviPart)
  change χ (P.zeroLeviPart ⟨m, m.property.1⟩) ^ 2 = 1 at h
  simpa only [hm] using h

private theorem isTempered_normalizedInduction_of_spherical
    [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μM : Measure P.zeroLevi.zeroGroup) [Measure.IsHaarMeasure μM]
    (μG : Measure R.zeroGroup) [Measure.IsHaarMeasure μG]
    (hR : R.IsInnerType) (hM : P.zeroLevi.IsInnerType) (hU : (π).IsUnitary)
    (hσT : IsTempered P.zeroLevi σ μM) (hν : ∀ X : P.splitPart, (ν X).re = 0)
    (hsph : ParabolicSphericalInductionStatement.{u, v}) :
    IsTempered R π μG := by
  obtain ⟨dM, dG, hweight⟩ := hsph 𝔸 G R P
  have hσXi : IsTemperedXi P.zeroLevi σ dM :=
    hσT.isTemperedXi_of_symmetry hM
      (fun m => P.zeroLevi.sphericalXi_inversion hM dM (m : P.zeroLeviSubgroup))
  have hlevi (a : σ.Space) (ha : a ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation σ.action) KM)
      (b : σ.Space) (hb : b ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation σ.action) KM) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : P.zeroLeviSubgroup,
        ‖⟪a, σ.action m b⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi dM m := by
    obtain ⟨C, hC, hbound⟩ := hσXi.exists_nonneg_norm_coefficient_le ha hb
    exact ⟨C, hC, fun m => hbound ⟨m, P.mem_zeroGroup_zeroLevi m⟩⟩
  have hπXi : IsTemperedXi R π dG := by
    refine ⟨fun g => hU (g : G), ?_⟩
    intro x hx y hy
    change x ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation ρ) K at hx
    change y ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation ρ) K at hy
    obtain ⟨C, hC⟩ := P.inducedCoefficients_le σ ν (dM := dM) (dG := dG)
      hweight hlevi hν hx hy
    exact ⟨C, fun g => hC (g : G)⟩
  exact hπXi.isTempered_of_sphericalXiLp sphericalXiLp hR inferInstance

section

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem zeroLevi_isInnerType_of_levi (hI : P.leviGroup.IsInnerType) :
    P.zeroLevi.IsInnerType := by
  let B := P.leviGroup.zeroReductive hI
  let lift (m : P.zeroLeviSubgroup) : P.leviGroup.zeroGroup :=
    ⟨⟨m, m.property.1⟩, m.property.2⟩
  let lower (m : P.leviGroup.zeroGroup) : P.zeroLeviSubgroup :=
    ⟨m.val.val, m.val.property, m.property⟩
  have hUnits (m : P.zeroLeviSubgroup) : P.zeroLevi.toUnits m = B.toUnits (lift m) := rfl
  have hLower (m : P.leviGroup.zeroGroup) : P.zeroLevi.toUnits (lower m) = B.toUnits m := rfl
  have hLie : (P.zeroLevi.lieAlgebra : Set 𝔸) = B.lieAlgebra := by
    ext X
    change X ∈ P.zeroLevi.lieAlgebra ↔ X ∈ B.lieAlgebra
    rw [P.zeroLevi.mem_lieAlgebra, B.mem_lieAlgebra]
    constructor
    · intro h t
      obtain ⟨m, hm⟩ := h t
      exact ⟨lift m, (congrArg (fun z : 𝔸ˣ => (z : 𝔸)) (hUnits m)).symm.trans hm⟩
    · intro h t
      obtain ⟨m, hm⟩ := h t
      exact ⟨lower m, (congrArg (fun z : 𝔸ˣ => (z : 𝔸)) (hLower m)).trans hm⟩
  let e := LieEquiv.ofEq P.zeroLevi.lieAlgebra B.lieAlgebra hLie
  let i : P.zeroLevi.complexLieAlgebra ≃ₗ[ℂ] B.complexLieAlgebra :=
    e.toLinearEquiv.baseChange ℝ ℂ _ _
  have hi (X Y : P.zeroLevi.complexLieAlgebra) : i ⁅X, Y⁆ = ⁅i X, i Y⁆ := by
    induction X using TensorProduct.inductionOn with
    | tmul a X =>
      induction Y using TensorProduct.inductionOn with
      | tmul b Y =>
        simp only [i, LieAlgebra.ExtendScalars.bracket_tmul, LinearEquiv.baseChange_tmul,
          LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie]
      | add Y Z hY hZ => rw [LieRing.lie_add, map_add, hY, hZ, map_add, LieRing.lie_add]
    | add X Z hX hZ => rw [LieRing.add_lie, map_add, hX, hZ, map_add, LieRing.add_lie]
  have hAdjoint (m : P.zeroLeviSubgroup) (X : P.zeroLevi.complexLieAlgebra) :
      B.complexAdjoint (lift m) (i X) = i (P.zeroLevi.complexAdjoint m X) := by
    induction X using TensorProduct.inductionOn with
    | tmul a X =>
      simp only [i, LinearEquiv.baseChange_tmul, LieEquiv.coe_toLinearEquiv,
        RealReductiveGroup.complexAdjoint_tmul]
      congr 1
    | add X Y hX hY => rw [map_add, map_add, hX, hY, map_add, map_add]
  have hdec (X : B.complexLieAlgebra) :
      ∃ Y : P.zeroLevi.complexLieAlgebra, X - i Y ∈ LieAlgebra.center ℂ B.complexLieAlgebra := by
    obtain ⟨Y, rfl⟩ := i.surjective X
    exact ⟨Y, by rw [sub_self]; exact (LieAlgebra.center ℂ _).zero_mem⟩
  intro m
  obtain ⟨w, hw, hwi⟩ := exists_innerAutomorphism_intertwines i.toLinearMap hi hdec
    (P.leviGroup.zeroReductive_isInnerType hI (lift m))
  convert hw using 1
  apply Units.ext
  apply LinearMap.ext
  intro X
  apply i.injective
  exact (hAdjoint m X).symm.trans (hwi X)

end

end Langlands.RealReductive.ParabolicPair

namespace Langlands.RealReductive

/-- Normalized induction at an imaginary exponent preserves temperedness of unitary data. -/
theorem unitaryInductionTempered.{u, v, w} :
    UnitaryInductionTemperedStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P _ _ _ _ μM _ μG _ σ ν hR hσU hσT hν
  have hI := (langlandsDecomposition 𝔸 G R P hR).2.2.1
  exact P.isTempered_normalizedInduction_of_spherical σ ν μM μG hR
    (P.zeroLevi_isInnerType_of_levi hI) (P.isUnitary_normalizedInduction σ ν hR hσU hν)
    hσT hν parabolicSphericalInduction

end Langlands.RealReductive
