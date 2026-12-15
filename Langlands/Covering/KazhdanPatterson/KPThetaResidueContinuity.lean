import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueCompactAverage
import Langlands.Covering.KazhdanPatterson.KPFlatChartRightTranslation
import Langlands.Covering.KazhdanPatterson.KPSectionParameterCharts
import Langlands.Covering.KazhdanPatterson.KPResidueContinuation
import Langlands.Covering.KazhdanPatterson.KPThetaResidueContinuityStatement

/-! # Continuity of exceptional residues on smooth sections -/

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

set_option maxHeartbeats 3200000 in
private theorem continuous_scaled_limit [Finite A] (hr : 0 < r)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ f ∈ 𝒮,
      Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (ν₀ : Fin r → ℂ) (𝓕 : Filter (Fin r → ℂ)) [𝓕.NeBot] [𝓕.IsCountablyGenerated]
    (h𝓕 : 𝓕 ≤ 𝓝 ν₀) (hU : U ∈ 𝓕) (N : (Fin r → ℂ) → ℂ)
    (θ : (E → ℂ) → E → ℂ) (hθ : ∀ a ∈ 𝒮, ∀ g,
      Tendsto (fun ν => N ν * Eis ν a g) 𝓕 (𝓝 (θ a g)))
    (f : E → ℂ) (hf : f ∈ 𝒮) : Continuous (θ f) := by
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
  classical
  let R (g : E) (ν : Fin r → ℂ) : S →L[ℂ] ℂ :=
    if h : ν ∈ U then N ν • (T g).val ⟨ν, h⟩ else 0
  have hR (g : E) : Tendsto (fun ν (s : S) => R g ν s) 𝓕 (𝓝 (fun s => θ (j s) g)) := by
    apply tendsto_pi_nhds.mpr
    intro s
    refine (hθ _ (hj s) g).congr' ?_
    filter_upwards [hU] with ν hν
    simp only [R, dite_eq_left hν, smul_apply, smul_eq_mul]
    exact congrArg (N ν * ·) ((T g).property ⟨ν, hν⟩ s).symm
  let residue (g : E) : S →L[ℂ] ℂ := continuousLinearMapOfTendsto (R g) (hR g)
  have he (g : E) (s : S) : residue g s = θ (j s) g := rfl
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
  have htrans (g : E) (x : s) : residue g (v (ν₀, x)) = θ f (g * lift x) := by
    have hvx : Tendsto (fun ν => v (ν, x)) 𝓕 (𝓝 (v (ν₀, x))) :=
      (hv.comp (continuous_id.prodMk continuous_const)).continuousAt.mono_left h𝓕
    have hlim := tendsto_apply_varying (R := R g) (H := fun a => θ (j a) g)
      (tendsto_pi_nhds.mp (hR g)) hvx
    rw [he]
    refine tendsto_nhds_unique hlim ((hθ f hf (g * lift x)).congr' ?_)
    filter_upwards [hU] with ν hν
    rw [← show T' g ν (v (ν, x)) = Eis ν f (g * lift x) from ht g x hν]
    simp only [R, T', dite_eq_left hν, smul_apply, smul_eq_mul]
  have harch (g : E) : ContinuousOn (fun x => θ f (g * lift x)) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((residue g).continuous.comp (hv.comp (continuous_const.prodMk continuous_id))).congr
      (fun x => htrans g x)
  let W' : Set E := {a | AdelicGL.infinite K r (p a) = 1 → ∀ g, θ f (g * a) = θ f g}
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
    refine tendsto_nhds_unique (hθ f hf (g * a)) ((hθ f hf g).congr' ?_)
    filter_upwards [hU] with ν hν
    rw [show Eis ν f (g * a) = Eis ν f g from hfin ⟨hν, hν⟩]
  rw [continuous_iff_continuousAt]
  intro g
  let coord := kpRelativeArchimedeanCoordinate D hOpen hπ g
  have hcoord : coord g ∈ s := by
    change (archimedeanGLCoordinates K r (AdelicGL.infinite K r (p (g⁻¹ * g)))).val ∈ s
    rwa [inv_mul_cancel, map_one, map_one, map_one, Units.val_one]
  have hlocal := ((harch g _ hcoord).continuousAt (hs.mem_nhds hcoord)).comp coord.continuous.continuousAt
  refine hlocal.congr ?_
  filter_upwards [eventually_kpArchimedean_decomposition D hOpen hπ hs hs1 hLift hLift1 hProj hW' g]
    with y hy
  obtain ⟨_, a, ha, hainf, hay⟩ := hy
  exact (ha hainf _).symm.trans (congrArg (θ f) hay)

/-- The given scalar continuation is continuous in the group variable throughout its
common regular domain, for all smooth inducing sections. -/
def KPContinuedEisensteinContinuity [Finite A] : Prop :=
  0 < r → IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ)),
    (∀ ν ∈ kpEisensteinConvergenceSet l, ∀ f ∈ 𝒮,
      Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν)) →
    (∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ ν ∈ U, ∀ f ∈ 𝒮, Continuous (Eis ν f)

/-- Use a constant net of evaluations in the translation argument. -/
theorem kpContinuedEisensteinContinuity [Finite A] :
    KPContinuedEisensteinContinuity D c hOpen hπ hA σ hσ (ε := ε) (ω := ω) (l := l) := by
  intro hr hω hl Eis U hdom hmer ν hν f hf
  exact continuous_scaled_limit D c hOpen hπ hA σ hσ hr hω hl Eis U hdom hmer
    ν (pure ν) (pure_le_nhds _) hν (fun _ => 1) (Eis ν)
    (fun a _ g => by simpa using (tendsto_pure_nhds (fun z => Eis z a g) ν)) f hf

set_option maxHeartbeats 3200000 in
private theorem continuous_residue [Finite A] (hr : 0 < r)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ f ∈ 𝒮,
      Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ)
    (θ : (E → ℂ) → E → ℂ) (hθ : IsKPExceptionalResidue D 𝒮 Λ Eis U θ)
    (f : E → ℂ) (hf : f ∈ 𝒮) : Continuous (θ f) := by
  let V : Set (Fin r → ℂ) := {ν | ν ∈ U ∧
    ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
  let N (ν : Fin r → ℂ) :=
    (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
      Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹
  have : NeBot (𝓝[V] 0) := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ (hmer f hf 1).2.1
  exact continuous_scaled_limit D c hOpen hπ hA σ hσ hr hω hl Eis U hdom hmer
    0 (𝓝[V] 0) nhdsWithin_le_nhds (mem_of_superset self_mem_nhdsWithin fun _ h => h.1)
    N θ hθ f hf

/-- The given exceptional residues are continuous on the adelic cover. -/
theorem kpThetaResidueContinuity : KPThetaResidueContinuityStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  intro ω l hω hl _ χ _ Λ hΛ Eis U hdom hmer θ hθ f hf
  exact continuous_residue D c hOpen hπ hA σ hσ (Nat.succ_pos _) hω hl Eis U
    (fun z hz a ha => hdom z hz a ha _ (isFlatBorelFamily_flatBorelFamily _ a)) hmer
    Λ (fun i j hij => (hΛ i j hij).1) θ hθ f hf

end Langlands.KazhdanPatterson
