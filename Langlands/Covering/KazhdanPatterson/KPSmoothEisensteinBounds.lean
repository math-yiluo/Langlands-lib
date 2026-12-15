import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueCompactAverage
import Langlands.Covering.KazhdanPatterson.KPFlatChartRightTranslation
import Langlands.Covering.KazhdanPatterson.KPSectionParameterCharts
import Langlands.Covering.KazhdanPatterson.KPResidueContinuation
import Langlands.Covering.KazhdanPatterson.KPCompactScalarBounds

/-! # Bounds for a given scalar continuation on smooth sections

The fixed-level chart and the translation argument are adapted from `KPThetaResidueContinuity`.
Here we retain the parameter dependence on the chart and use Baire tests at its centre.
-/
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold Topology CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω
local notation "std" => GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
local notation "k" => kpSectionGrowthExponent K l
local notation "M" => ArchimedeanMatrix K r

open Langlands.Global.ArchimedeanGL Langlands.Automorphic.GroupSchemeFunctions
open NumberField
open scoped Classical Matrix.Norms.Operator
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 80000

private theorem sequential_of_complete_metric (X : Type*) [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] : SequentialSpace X := inferInstance

set_option maxHeartbeats 4600000 in
theorem kpSmoothEisensteinBounds [Finite A] (hr : 0 < r)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ f ∈ 𝒮,
      Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (V : Set (Fin r → ℂ)) (hV : V ⊆ U) (N : (Fin r → ℂ) → ℂ)
    (hlim : ∀ a ∈ 𝒮, ∀ g, ∃ w, Tendsto (fun z => N z * Eis z a g) (𝓝[V] 0) (𝓝 w))
    (f : E → ℂ) (hf : f ∈ 𝒮) :
    (∀ z ∈ U, Continuous (Eis z f)) ∧ ∀ C : Set E, IsCompact C →
      (∀ x, OffDivisorAt x (fun y => ∃ M₀ : ℝ, ∀ᶠ z in 𝓝[U] y, ∀ b ∈ C, ‖Eis z f b‖ ≤ M₀)) ∧
      (∀ y ∈ U, ∃ M₀ : ℝ, ∀ᶠ z in 𝓝[U] y, ∀ b ∈ C, ‖Eis z f b‖ ≤ M₀) ∧
      (∃ M₀ : ℝ, ∀ᶠ z in 𝓝[V] 0, ∀ b ∈ C, ‖N z * Eis z f b‖ ≤ M₀) := by
  let := D.adelic_isTopologicalGroup hOpen
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsmooth
  have hstd : GroupScheme.IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  obtain ⟨s, lift, hs, hs1, hsu, hLift, hLift1, hProj⟩ := exists_kpArchimedeanUnitLift D hOpen hπ
  obtain ⟨W, hW, hLevel⟩ :=
    exists_commonFiniteLevel_flatBorelRightTranslate hf.1.2.2.1 hProj hOpen hπ
  let Z := (Fin r → ℂ) × ↥s
  let F (z : Z) := flatBorelRightTranslate p z.1 (lift z.2) f
  let L : Subgroup E := {
    carrier := {a | AdelicGL.infinite K r (p a) = 1 ∧ ∀ z g, F z (g * a) = F z g}
    one_mem' := by simp
    mul_mem' := by
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact ⟨by rw [map_mul, map_mul, ha, hb, one_mul], fun z g => by
        rw [← mul_assoc, hb', ha']⟩
    inv_mem' := by
      rintro a ⟨ha, ha'⟩
      exact ⟨by rw [map_inv, map_inv, ha, inv_one], fun z g => by
        simpa only [inv_mul_cancel_right] using (ha' z (g * a⁻¹)).symm⟩ }
  have hproj (y : E) :
      AdelicGroupPoints.infinite K (kpLinearScheme K r) (linearSchemeProjection p y) = 1 ↔
        AdelicGL.infinite K r (p y) = 1 := by
    rw [← (GeneralLinearGroupPoints.infiniteHomeomorph K r).injective.eq_iff,
      GeneralLinearGroupPoints.infiniteHomeomorph_infinite,
      adelicHomeomorph_linearSchemeProjection, map_one]
  have hL : IsFiniteLevelSubgroup (linearSchemeProjection p) L := by
    refine ⟨fun y hy => (hproj y).mpr hy.1, W, hW, fun y hy hinf => ?_⟩
    have he := (hproj y).mp hinf
    exact ⟨he, fun z => hLevel y hy he z.1 z.2 z.2.property⟩
  let π₀ := linearSchemeProjection p
  let 𝔉 := UniformGrowthFrechetSpace hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L
  let S := kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc std hr hstd (k : ℝ) L
  let j := kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
    hsmooth hcalc std hr hstd (k : ℝ) L
  have hF (z : Z) : F z ∈ 𝒮 :=
    flatBorelRightTranslate_mem_kpEisensteinSections hf z.1 (lift z.2)
  have hFL (z : Z) : IsRightInvariantUnder L (F z) := fun _ ha => ha.2 z
  let v (z : Z) : S := kpFixedLevelSectionSpace.ofSection D c hOpen hπ hA σ hσ hω hl
    hsmooth hcalc hr hstd L (F z) (hF z) (hFL z)
  have hjv (z : Z) : j (v z) = F z := rfl
  have hv : Continuous v := by
    apply kpFixedLevelSectionSpace.continuous_of_compactEnvelopingDerivatives D c hOpen hπ hA σ hσ
      hl hsmooth hcalc hr hstd L v
    intro d C hC z₀ δ hδ
    have hc := (contDiffOn_kpCompactEnvelopingCoordinate_flatBorelRightTranslate
      (D := D) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) (ω₀ := ω)
      hf hs hs1 hsu hLift hLift1 hProj d ⟨C, hC⟩).continuousOn.comp_continuous
      (show Continuous (fun z : Z => (z.1, z.2.val)) from
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, z.2.property⟩)
    filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto z₀) δ hδ] with z hz y hy
    rw [dist_eq_norm] at hz
    rw [ContinuousMap.norm_lt_iff _ hδ] at hz
    exact hz ⟨y, hy⟩
  have hp : IsFiniteCentralCovering π₀ := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  let : IsTopologicalAddGroup 𝔉 :=
    UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L hp.isCoveringMap
  let : ContinuousSMul ℂ 𝔉 :=
    UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L hp.isCoveringMap
  let : LocallyConvexSpace ℝ 𝔉 :=
    UniformGrowthFrechetSpace.locallyConvexSpace hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L hp.isCoveringMap
  let : UniformSpace 𝔉 := IsTopologicalAddGroup.rightUniformSpace 𝔉
  let : IsUniformAddGroup 𝔉 := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace 𝔉 := by
    have hi := UniformGrowthFrechetSpace.isInducing_derivativeCoordinates hsmooth hcalc std π₀ 1
      hr hstd (k : ℝ) L hp.isCoveringMap
    exact (AddMonoidHom.isUniformInducing_of_isInducing hi).completeSpace
      (UniformGrowthFrechetSpace.isClosed_range_derivativeCoordinates hsmooth hcalc std π₀ 1
        hr hstd (k : ℝ) L hp hL).isComplete
  let : CompleteSpace S := (kpFixedLevelSectionSpace.isClosed D c hOpen hπ hA σ hσ ω
    hsmooth hcalc std hr hstd (k : ℝ) L hL).isComplete.completeSpace_coe
  let : IsCompletelyMetrizableSpace S :=
    kpFixedLevelSectionSpace.isCompletelyMetrizableSpace D c hOpen hπ hA σ hσ ω
      hsmooth hcalc std hr hstd (k : ℝ) L hL
  let : BaireSpace S := BaireSpace.of_completelyPseudoMetrizable
  let : SequentialSpace S := sequential_of_complete_metric S
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have hj (s : S) : j s ∈ 𝒮 := s.property
  have heval := kpFixedLevelSectionSpace.continuous_eval D c hOpen hπ hA σ hσ ω
    hsmooth hcalc std hr hstd (k : ℝ) L
  let : LocallyConvexSpace ℝ S := LocallyConvexSpace.induced (S.subtype.restrictScalars ℝ)
  let : ContinuousSMul ℂ S := inferInstance
  let : T2Space S := inferInstance
  let : IsUniformAddGroup S := IsUniformAddGroup.comap S.subtype
  let : BarrelledSpace ℂ S := inferInstance
  have hch : (kpEisensteinConvergenceSet l).Nonempty := by
    obtain ⟨z, hz, _⟩ := exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l 0
    exact ⟨z, hz⟩
  let T (g : E) := kpContinuedEisensteinEvaluation D c hOpen hπ hA σ hσ hω hl j hj heval
    g (fun s ν => Eis ν (j s) g) (fun s => hmer _ (hj s) g)
    (fun z hz s => congrFun (hdom z hz _ (hj s)) g)
  let e (y : E) : S →L[ℂ] ℂ := ⟨(LinearMap.proj y).comp j, heval y⟩
  have hsep (a b : S) (hab : ∀ y, e y a = e y b) : a = b :=
    Subtype.ext (Subtype.ext (show j a = j b from funext hab))
  let T' (g : E) (ν : Fin r → ℂ) : S →L[ℂ] ℂ :=
    if h : ν ∈ U then (T g).val ⟨ν, h⟩ else 0
  have hT' (g : E) (ν) (hν : ν ∈ U) (a : S) : T' g ν a = Eis ν (j a) g := by
    simp only [T', dite_eq_left hν]
    exact (T g).property _ a
  have htm (g : E) (a : S) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun z => T' g z a) U :=
    (hmer _ (hj a) g).congr_domain (fun z hz => hT' g z hz a)
  have ht (g : E) (x : s) : EqOn (fun ν => T' g ν (v (ν, x)))
      (fun ν => Eis ν f (g * lift x)) U := by
    refine eqOn_of_meromorphic_forms (htm g) (hmer f hf (g * lift x)) e hsep
      (hv.comp (continuous_id.prodMk continuous_const)) ?_
      (isOpen_kpEisensteinConvergenceSet l) hch ?_
    · intro y
      change Differentiable ℂ (fun ν => flatBorelRightTranslate p ν (lift x) f y)
      simp only [flatBorelRightTranslate, flatBorelFamily_eq_borelIwasawaHeightCharacter,
        borelIwasawaHeightCharacter, Pi.neg_apply]
      fun_prop
    · intro z hz
      dsimp only
      rw [hT' g z hz.2, hdom z hz.1 _ (hj _), hdom z hz.1 f hf, hjv]
      simp only [F, flatBorelFamily_flatBorelRightTranslate, kpEisensteinSeries,
        genuineEisensteinSeries, mul_assoc]
  let W' : Set E := {a | AdelicGL.infinite K r (p a) = 1 →
    ∀ g, ∀ z ∈ U, Eis z f (g * a) = Eis z f g}
  have hW' : W' ∈ 𝓝 (1 : E) := by
    have hp' := kpNumberFieldAdelicProjection_continuous D hOpen hπ
    filter_upwards [hf.1.2.2.1, eventually_mem_standardCompact hp'] with a ha hc hainf g
    have hfin : EqOn (fun z => Eis z f (g * a)) (fun z => Eis z f g) (U ∩ U) := by
      refine (hmer f hf (g * a)).eqOn_of_eqOn_open (hmer f hf g)
        (isOpen_kpEisensteinConvergenceSet l) hch ?_
      intro z hz
      have heq := flatBorelFamily_comp_right_of_mem_standardCompact p z f (hc hainf)
      rw [show (fun y => f (y * a)) = f from funext (ha hainf)] at heq
      dsimp only
      rw [hdom z hz.1 f hf]
      conv => rhs; rw [heq]
      simp only [kpEisensteinSeries, genuineEisensteinSeries, mul_assoc]
    exact fun z hz => hfin ⟨hz,hz⟩
  -- On a fixed neighbourhood in the group variable, a single family of continuous forms
  -- at the centre evaluates a jointly continuous family of input vectors.
  have chart (g : E) : ∃ w : (Fin r → ℂ) × E → S, ∃ G ∈ 𝓝 g, IsOpen G ∧
      ∀ b ∈ G, (∀ z, ContinuousAt w (z,b)) ∧ ∀ z ∈ U, Eis z f b = T' g z (w (z,b)) := by
    let jg := kpRelativeArchimedeanCoordinate D hOpen hπ g
    let u (b : E) : s := if h : jg b ∈ s then ⟨jg b,h⟩ else ⟨1,hs1⟩
    let w (a : (Fin r → ℂ) × E) := v (a.1,u a.2)
    obtain ⟨G,hG,hGo,hg⟩ := _root_.mem_nhds_iff.mp
      (eventually_kpArchimedean_decomposition D hOpen hπ hs hs1 hLift hLift1 hProj hW' g)
    refine ⟨w,G,hGo.mem_nhds hg,hGo,?_⟩
    intro b hb
    obtain ⟨hj,a,ha,hinf,hab⟩ := hG hb
    have hu : ContinuousAt u b := by
      rw [ContinuousAt,tendsto_subtype_rng]
      have hu' : (u b).val = jg b := by simp [u,show jg b ∈ s from hj]
      rw [hu']
      refine (jg.continuous.tendsto b).congr' ?_
      filter_upwards [jg.continuous.continuousAt.preimage_mem_nhds (hs.mem_nhds hj)] with t ht
      simp [u, show jg t ∈ s from ht]
    refine ⟨fun z => hv.continuousAt.comp (continuousAt_fst.prodMk
      (hu.comp (f := @Prod.snd (Fin r → ℂ) E) (x := (z,b)) continuousAt_snd)), fun z hz => ?_⟩
    have heq : T' g z (w (z,b)) = Eis z f (g * lift (u b)) := ht g (u b) hz
    rw [heq, show (u b).val = jg b by simp [u,show jg b ∈ s from hj]]
    exact (congrArg (Eis z f) hab.symm).trans (ha hinf _ z hz)
  have control (g : E) : ∃ G ∈ 𝓝 g,
      (∀ x, OffDivisorAt x (fun y => ∀ b ∈ G, JointBound (fun z => Eis z f) U y b)) ∧
      (∀ y ∈ U, JointBound (fun z => Eis z f) U y g) ∧
      JointBound (fun z b => N z * Eis z f b) V 0 g := by
    obtain ⟨w,G,hG,hGo,hw⟩ := chart g
    obtain ⟨a,ha⟩ := exists_joint_bound_test (T' g) U
    have aux (b) (hb : b ∈ G) (y) (h : ∃ M₀ : ℝ, ∀ᶠ z in 𝓝[U] y, ‖T' g z a‖ ≤ M₀) :
        JointBound (fun z => Eis z f) U y b :=
      (ha y h _).comp (v := w) ((hw b hb).1 y)
        ((hGo.eventually_mem hb).mono fun t ht' => (hw t ht').2)
    refine ⟨G,hG,fun x => (offDivisorAt_scalar_bound (htm g a) x).mono
      (fun y h b hb => aux b hb y h),?_,?_⟩
    · intro y hy
      apply aux g (mem_of_mem_nhds hG) y
      have hc := (isMeromorphicOn_iff.mp (htm g a)).2.2.1.continuousOn y hy
      exact ⟨‖T' g y a‖ + 1,(hc.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
        fun _ h => le_of_lt h⟩
    · let R (z : Fin r → ℂ) := N z • T' g z
      obtain ⟨b,hb⟩ := exists_joint_bound_test R V
      obtain ⟨t,ht'⟩ := hlim (j b) (hj b) g
      have htR : Tendsto (fun z => R z b) (𝓝[V] 0) (𝓝 t) := by
        refine ht'.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [R,smul_apply,smul_eq_mul,hT' g z (hV hz)]
      have hbb : ∃ M₀ : ℝ, ∀ᶠ z in 𝓝[V] 0, ‖R z b‖ ≤ M₀ :=
        ⟨‖t‖ + 1,(htR.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h⟩
      refine (hb 0 hbb _).comp (v := w) ((hw g (mem_of_mem_nhds hG)).1 0) ?_
      filter_upwards [hG] with y hy z hz
      exact congrArg (N z * ·) ((hw y hy).2 z (hV hz))
  constructor
  · intro z hz
    rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨w,G,hG,_,hw⟩ := chart g
    have hw' : ContinuousAt (fun b => w (z,b)) g :=
      ((hw g (mem_of_mem_nhds hG)).1 z).comp (continuousAt_const.prodMk continuousAt_id)
    exact ((T' g z).continuous.continuousAt.comp hw').congr
      (Filter.Eventually.mono hG fun b hb => ((hw b hb).2 z hz).symm)
  intro C hC
  choose G hG h₁ h₂ h₃ using control
  exact ⟨fun x => compact_offDivisorAt (F := fun z => Eis z f) hC fun g => ⟨G g,hG g,h₁ g x⟩,
    fun y hy => compact_bound (F := fun z => Eis z f) hC fun g _ => h₂ g y hy,
    compact_bound (F := fun z b => N z * Eis z f b) hC fun g _ => h₃ g⟩

end Langlands.KazhdanPatterson
