import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Analysis.FixedSupportTestFamily
import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.Representation.RealReductive.CompactCentreCharacterExtensionStatement
import Langlands.Representation.RealReductive.CompactCentreDerivedCharacter
import Langlands.Representation.RealReductive.GlobalCharacterTraceClass

/-! # Transferring test functions and regular characters to the compact central product -/

noncomputable section

open Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

open private contMDiff_from_realization from
  Langlands.Representation.RealReductive.GlobalCharacterTraceClass

open private kernelAverage kernelAverage_eq_of_map_eq integral_kernelAverage_smul from
  Langlands.Representation.RealReductive.CompactCentreDerivedCharacter

private theorem measurable_of_cover {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [LindelofSpace Y]
    {q : X → Y} (hq : IsLocalHomeomorph q) (hqsurj : Function.Surjective q)
    {f : Y → ℂ} (hf : Measurable (f ∘ q)) : Measurable f := by
  classical
  choose e he hqe using hq
  have hcov : univ ⊆ ⋃ x, (e x).target := by
    intro y _
    obtain ⟨x, rfl⟩ := hqsurj y
    exact mem_iUnion.mpr ⟨x, hqe x ▸ (e x).map_source (he x)⟩
  obtain ⟨I, hI, hIU⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (e x).target) (fun x => (e x).open_target) hcov
  intro s hs
  have hm (x : X) : MeasurableSet (f ⁻¹' s ∩ (e x).target) := by
    let g := (e x).target.piecewise (e x).symm (fun _ => x)
    have hg : Measurable g :=
      (e x).continuousOn_symm.measurable_piecewise continuousOn_const (e x).open_target.measurableSet
    have heq : f ⁻¹' s ∩ (e x).target = ((f ∘ q) ∘ g) ⁻¹' s ∩ (e x).target := by
      ext y
      simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
      by_cases hy : y ∈ (e x).target
      · simp only [g, Set.piecewise_eq_of_mem _ _ _ hy, congrFun (hqe x) ((e x).symm y),
          (e x).right_inv hy]
      · simp [hy]
    rw [heq]
    exact ((hf.comp hg) hs).inter (e x).open_target.measurableSet
  have hunion : f ⁻¹' s = ⋃ x ∈ I, f ⁻¹' s ∩ (e x).target := by
    refine le_antisymm (fun y hy => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hIU (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hx, hy, hxy⟩
  rw [hunion]
  exact MeasurableSet.biUnion hI fun x _ => hm x

private theorem exists_measurable_regularRepresentative {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {m : Measure X} {θ : X → ℂ} {s : Set X}
    (hθ : AEStronglyMeasurable θ m) (hc : ContinuousOn θ s) (hs : MeasurableSet s) :
    ∃ θ' : X → ℂ, Measurable θ' ∧ θ' =ᵐ[m] θ ∧ EqOn θ' θ s := by
  classical
  let θ₀ := s.piecewise θ (fun _ => 0)
  let θ' := s.piecewise θ₀ (hθ.mk θ)
  have hm : Measurable θ₀ := hc.measurable_piecewise continuousOn_const hs
  have heq : EqOn θ' θ s := fun x hx => by simp [θ', θ₀, hx]
  refine ⟨θ', hm.piecewise hs hθ.stronglyMeasurable_mk.measurable, ?_, heq⟩
  filter_upwards [hθ.ae_eq_mk] with x hx
  by_cases h : x ∈ s
  · exact heq h
  · simpa [θ', h] using hx.symm

private theorem kernelAverage_eq_of_invariant_at {H K : Type*} [Group H] [Group K]
    {q : H →* K} [Fintype q.ker] {ψ : H → ℂ} {p : H}
    (h : ∀ k : q.ker, ψ ((k : H) * p) = ψ p) : kernelAverage q ψ p = ψ p := by
  have hc : (Fintype.card q.ker : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [kernelAverage, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : CompactCentreDerivedProduct R)

private theorem contMDiff_realExp {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (S : RealReductiveGroup 𝔸 H) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := S.expChartedSpace
    ContMDiff 𝓘(ℝ, S.lieAlgebra) 𝓘(ℝ, S.lieAlgebra) ∞ S.exp := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := S.expChartedSpace
  apply contMDiff_from_realization S
  simp_rw [S.coe_toUnits_exp]
  exact ((contDiff_exp 𝔸).comp S.lieAlgebra.toSubmodule.subtypeL.contDiff).contMDiff

private theorem contMDiff_derivedCentreMultiplication :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := P.derivedGroup.expChartedSpace
    letI := P.centralTorus.expChartedSpace
    ContMDiff (𝓘(ℝ, P.derivedGroup.lieAlgebra).prod 𝓘(ℝ, P.centralTorus.lieAlgebra))
      𝓘(ℝ, R.lieAlgebra) ∞ (derivedCentreMultiplication G) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := P.derivedGroup.expChartedSpace
  let := P.centralTorus.expChartedSpace
  let : ChartedSpace (P.derivedGroup.lieAlgebra × P.centralTorus.lieAlgebra)
      (commutator G × centreIdentityComponent G) :=
    prodChartedSpace P.derivedGroup.lieAlgebra (commutator G)
      P.centralTorus.lieAlgebra (centreIdentityComponent G)
  rw [← modelWithCornersSelf_prod]
  apply contMDiff_from_realization R
  rw [modelWithCornersSelf_prod]
  have hval : (fun a => (R.toUnits (derivedCentreMultiplication G a) : 𝔸)) =
      (fun a => (P.derivedGroup.toUnits a.1 : 𝔸) * (P.centralTorus.toUnits a.2 : 𝔸)) := by
    funext a
    change (R.toUnits ((a.1 : G) * (a.2 : G)) : 𝔸) = _
    rw [map_mul, Units.val_mul, P.derived_toUnits, P.central_toUnits]
    rfl
  rw [hval]
  let : ContMDiffMul 𝓘(ℝ, 𝔸) ∞ 𝔸 :=
    ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
  exact ((Bridge.contMDiff_coe_toUnits P.derivedGroup).comp contMDiff_fst).mul
    ((Bridge.contMDiff_coe_toUnits P.centralTorus).comp contMDiff_snd)

section Average

variable [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]
  (τ : Measure (centreIdentityComponent G)) [IsFiniteMeasure τ]

set_option maxHeartbeats 800000 in
private theorem contMDiff_weightedTorusAverage
    {Ψ : commutator G × centreIdentityComponent G → ℂ}
    (hs : letI := moduleNormedRing 𝔸
          letI := moduleNormedAlgebra 𝔸
          letI := P.derivedGroup.expChartedSpace
          letI := P.centralTorus.expChartedSpace
          ContMDiff (𝓘(ℝ, P.derivedGroup.lieAlgebra).prod 𝓘(ℝ, P.centralTorus.lieAlgebra))
            𝓘(ℝ, ℂ) ∞ Ψ) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := P.derivedGroup.expChartedSpace
    ContMDiff 𝓘(ℝ, P.derivedGroup.lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (fun d => ∫ z, Ψ (d, z) ∂τ) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := P.derivedGroup.expChartedSpace
  let := P.centralTorus.expChartedSpace
  let := P.derivedGroup.lieGroup ∞
  let := P.centralTorus.lieGroup ∞
  let := P.torus_compact
  let := P.centralTorus.t2Space
  let := P.centralTorus.secondCountableTopology
  intro d
  apply P.derivedGroup.contMDiffAt_iff_contDiffAt_mul_exp.mpr
  let Φ (z : centreIdentityComponent G) (X : P.derivedGroup.lieAlgebra) :=
    Ψ (d * P.derivedGroup.exp X, z)
  have hΦ : SmoothCompactFamily Φ := by
    have hD : ContMDiff 𝓘(ℝ, P.derivedGroup.lieAlgebra) 𝓘(ℝ, P.derivedGroup.lieAlgebra) ∞
        (fun X => d * P.derivedGroup.exp X) := contMDiff_const.mul (contMDiff_realExp P.derivedGroup)
    refine ⟨fun z => (hs.comp (hD.prodMk contMDiff_const)).contDiff,
      ?_, ⟨univ, isCompact_univ, fun z hz => (hz (mem_univ z)).elim⟩⟩
    intro i
    apply continuous_iff_continuousAt.mpr
    intro p
    let e := P.centralTorus.expChart p.1
    have hp : p.1 ∈ e.source := (P.centralTorus.expChartedSpace).mem_chart_source p.1
    let F (a : P.centralTorus.lieAlgebra × P.derivedGroup.lieAlgebra) :=
      Φ (p.1 * P.centralTorus.exp a.1) a.2
    have hF : ContDiff ℝ ∞ F := by
      have hT : ContMDiff 𝓘(ℝ, P.centralTorus.lieAlgebra) 𝓘(ℝ, P.centralTorus.lieAlgebra) ∞
          (fun Y => p.1 * P.centralTorus.exp Y) := contMDiff_const.mul (contMDiff_realExp P.centralTorus)
      have h := hs.comp ((hD.comp contMDiff_snd).prodMk (hT.comp contMDiff_fst))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiff
    have hc : ContinuousAt
        (fun a : centreIdentityComponent G × P.derivedGroup.lieAlgebra => (e a.1, a.2)) p :=
      ((e.continuousAt hp).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    refine ((continuous_iteratedFDeriv_snd hF i).continuousAt.comp hc).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (e.open_source.mem_nhds hp)] with a ha
    have he : p.1 * P.centralTorus.exp (e a.1) = a.1 :=
      (P.centralTorus.expChart_symm_apply p.1 (e a.1)).symm.trans (e.left_inv ha)
    simp only [Function.comp_apply, F, he]
  exact (contDiff_integral_family (μ := τ) hΦ).contDiffAt

private theorem weightedTorusAverage_mem_testFunction {f : G → ℂ}
    (hf : f ∈ TestFunction R (1 : R.splitComponent →* ℂˣ))
    (χ : centreIdentityComponent G →* ℂˣ) (hχ : Continuous χ) :
    (fun d => ∫ z, f (derivedCentreMultiplication G (d, z)) * (χ z : ℂ) ∂τ) ∈
      TestFunction P.derivedGroup (1 : P.derivedGroup.splitComponent →* ℂˣ) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := P.derivedGroup.expChartedSpace
  let := P.centralTorus.expChartedSpace
  obtain ⟨hfs, hfc⟩ :=
    (R.mem_testFunction_of_fullSlice P.target_zeroGroup P.target_lieSplitComponent).mp hf
  let q := derivedCentreMultiplication G
  let ψ : commutator G × centreIdentityComponent G → ℂ := fun a => f (q a) * (χ a.2 : ℂ)
  have hs : ContMDiff (𝓘(ℝ, P.derivedGroup.lieAlgebra).prod 𝓘(ℝ, P.centralTorus.lieAlgebra))
      𝓘(ℝ, ℂ) ∞ ψ := by
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
      ⟨by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
    exact (hfs.comp P.contMDiff_derivedCentreMultiplication).mul
      ((P.smooth_torus_character χ hχ).comp contMDiff_snd)
  refine (P.derivedGroup.mem_testFunction_of_fullSlice P.derived_zeroGroup
    P.derived_lieSplitComponent).mpr ⟨P.contMDiff_weightedTorusAverage τ hs, ?_⟩
  have hK := P.finiteCentralCover.isProperMap.isCompact_preimage hfc
  refine HasCompactSupport.intro (hK.image continuous_fst) fun d hd => ?_
  apply integral_eq_zero_of_ae
  filter_upwards with z
  have hz : q (d, z) ∉ tsupport f := fun h => hd ⟨(d, z), h, rfl⟩
  change f (q (d, z)) * (χ z : ℂ) = 0
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

end Average

section Measure

variable [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
  {ν : Measure P.derivedGroup.zeroGroup} [ν.IsHaarMeasure]
  {π : HilbertRepresentation.{v, w} G}
  {χ : centreIdentityComponent G →* ℂˣ} {ΘD : P.derivedGroup.zeroGroup → ℂ}

private theorem characterProduct_invariant_at
    [MeasurableSpace (commutator G)] [BorelSpace (commutator G)]
    (hΘD : IsRegularCharacterFunction (π.restrict (commutator G))
      (1 : P.derivedGroup.splitComponent →* ℂˣ) ν ΘD)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x)
    {θ : commutator G → ℂ}
    (heq : EqOn θ (ΘD ∘ (P.derivedGroup.fullSliceEquiv P.derived_zeroGroup).symm)
      P.derivedGroup.regularSet)
    (k : (derivedCentreMultiplication G).ker)
    (p : commutator G × centreIdentityComponent G) (hp : P.derivedGroup.IsRegular p.1) :
    (χ ((k : commutator G × centreIdentityComponent G) * p).2 : ℂ) *
        θ ((k : commutator G × centreIdentityComponent G) * p).1 = (χ p.2 : ℂ) * θ p.1 := by
  let q := derivedCentreMultiplication G
  let eD := P.derivedGroup.fullSliceEquiv P.derived_zeroGroup
  have hk : q (k : commutator G × centreIdentityComponent G) = 1 := k.property
  have hreg (d : commutator G) (hd : P.derivedGroup.IsRegular d) :
      P.derivedGroup.IsRegular (k.val.1 * d) := by
    have hd' : R.IsRegular (q (d, 1)) := (P.regular_iff d 1).mpr hd
    have he : q (k.val.1 * d, k.val.2) = q (d, 1) := by
      rw [show (k.val.1 * d, k.val.2) = k.val * (d, 1) from
        Prod.ext rfl (mul_one k.val.2).symm]
      rw [map_mul, hk, one_mul]
    exact (P.regular_iff _ _).mp (he ▸ hd')
  have hs (x : π.Space) : (π.restrict (commutator G)).action k.val.1 x =
      (χ k.val.2 : ℂ)⁻¹ • x := by
    apply (eq_inv_smul_iff₀ (χ k.val.2).ne_zero).mpr
    have ha := action_product hχ k.val.1 k.val.2 x
    change π.action (q k.val) x = (χ k.val.2 : ℂ) • π.action (k.val.1 : G) x at ha
    change (χ k.val.2 : ℂ) • π.action (k.val.1 : G) x = x
    simpa only [hk, map_one, one_apply_eq_self] using ha.symm
  have hc := P.derivedGroup.fullSliceCharacter_mul P.derived_zeroGroup
    P.derived_lieSplitComponent hΘD k.val.1 (χ k.val.2 : ℂ)⁻¹ hs hreg p.1 hp
  change (χ (k.val.2 * p.2) : ℂ) * θ (k.val.1 * p.1) = _
  rw [heq (hreg p.1 hp), heq hp]
  change (χ (k.val.2 * p.2) : ℂ) * ΘD (eD.symm (k.val.1 * p.1)) =
    (χ p.2 : ℂ) * ΘD (eD.symm p.1)
  rw [hc, map_mul, Units.val_mul]
  field_simp [(χ k.val.2).ne_zero]
  rfl

end Measure

set_option maxHeartbeats 1500000 in
/-- A regular character of the derived action extends to the product with the torus
character on regular elements. -/
theorem exists_regularCharacterFunction_of_restrict :
    CompactCentreCharacterExtensionStatement.{u, v, w} P := by
  intro _ _ ν _ _ _ τ _ _ _ _ μ _ π χ ΘD hμ hΘD hχcont hχ
  classical
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := P.derivedGroup.expChartedSpace
  let := P.centralTorus.expChartedSpace
  let : T2Space G := R.t2Space
  let : SecondCountableTopology G := R.secondCountableTopology
  let : SecondCountableTopology (commutator G) := P.derivedGroup.secondCountableTopology
  let : SecondCountableTopology (centreIdentityComponent G) := P.centralTorus.secondCountableTopology
  let : LocallyCompactSpace (commutator G) :=
    ChartedSpace.locallyCompactSpace P.derivedGroup.lieAlgebra (commutator G)
  let : LocallyCompactSpace (centreIdentityComponent G) :=
    ChartedSpace.locallyCompactSpace P.centralTorus.lieAlgebra (centreIdentityComponent G)
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (commutator G) := borel (commutator G)
  let : BorelSpace (commutator G) := ⟨rfl⟩
  let e := R.fullSliceEquiv P.target_zeroGroup
  let eD := P.derivedGroup.fullSliceEquiv P.derived_zeroGroup
  let q := derivedCentreMultiplication G
  let : Fintype q.ker := P.finiteCentralCover.finite_ker.fintype
  let mG := μ.map e
  let mD := ν.map eD
  let m := mD.prod τ
  let : mD.IsHaarMeasure := eD.isHaarMeasure_map ν
  have hq : Continuous q := P.finiteCentralCover.isLocalHomeomorph.continuous
  have hpush : m.map q = mG := by
    have he : Measurable (e : R.zeroGroup → G) := e.continuous.measurable
    let liftSlice := Prod.map (eD : P.derivedGroup.zeroGroup → commutator G)
      (id : centreIdentityComponent G → centreIdentityComponent G)
    have hlift : Measurable liftSlice := eD.continuous.measurable.prodMap measurable_id
    have hmap := Measure.map_prod_map ν τ eD.continuous.measurable measurable_id
    rw [Measure.map_id] at hmap
    change ((ν.map eD).prod τ).map q = μ.map e
    rw [show (ν.map eD).prod τ = (ν.prod τ).map liftSlice from hmap,
      Measure.map_map hq.measurable hlift]
    change (ν.prod τ).map (e ∘ P.zeroGroupMultiplication) = μ.map e
    rw [← Measure.map_map he P.continuous_zeroGroupMultiplication.measurable, hμ]
  have hqμ : MeasurePreserving q m mG := ⟨hq.measurable, hpush⟩
  let θD := ΘD ∘ eD.symm
  have hθD : LocallyIntegrable θD mD :=
    P.derivedGroup.locallyIntegrable_fullSliceCharacter P.derived_zeroGroup
      P.derived_lieSplitComponent hΘD
  have hθDc : ContinuousOn θD P.derivedGroup.regularSet :=
    hΘD.1.comp eD.symm.continuous.continuousOn (fun d hd => hd)
  obtain ⟨θ, hθm, hθae, hθr⟩ := exists_measurable_regularRepresentative
    hθD.aestronglyMeasurable hθDc P.derivedGroup.isOpen_regularSet.measurableSet
  let ψ : commutator G × centreIdentityComponent G → ℂ := fun p => (χ p.2 : ℂ) * θ p.1
  have hχc : Continuous (fun z => (χ z : ℂ)) := Units.continuous_val.comp hχcont
  have hψm : Measurable ψ := (hχc.measurable.comp measurable_snd).mul (hθm.comp measurable_fst)
  obtain ⟨s, hs⟩ := P.finiteCentralCover.surjective.hasRightInverse
  let θG := kernelAverage q ψ ∘ s
  have hdesc (p : commutator G × centreIdentityComponent G) :
      θG (q p) = kernelAverage q ψ p := kernelAverage_eq_of_map_eq ψ (hs (q p))
  have hθGm : Measurable θG := by
    apply measurable_of_cover P.finiteCentralCover.isLocalHomeomorph P.finiteCentralCover.surjective
    change Measurable (θG ∘ q)
    rw [show θG ∘ q = kernelAverage q ψ from funext hdesc]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      hψm.comp (continuous_const.mul continuous_id).measurable)
  have hreg (p : commutator G × centreIdentityComponent G) (hp : R.IsRegular (q p)) :
      θG (q p) = ψ p := by
    rw [hdesc]
    apply kernelAverage_eq_of_invariant_at
    exact fun k => P.characterProduct_invariant_at hΘD hχ hθr k p ((P.regular_iff _ _).mp hp)
  have hθGc : ContinuousOn θG R.regularSet := by
    have hψc : ContinuousOn ψ (q ⁻¹' R.regularSet) :=
      (hχc.comp continuous_snd).continuousOn.mul
        ((hθDc.congr hθr).comp continuous_fst.continuousOn
          (fun p hp => (P.regular_iff p.1 p.2).mp hp))
    intro g hg
    obtain ⟨p, rfl⟩ := P.finiteCentralCover.surjective g
    apply ContinuousAt.continuousWithinAt
    have hcomp : ContinuousAt (θG ∘ q) p :=
      (hψc.congr hreg).continuousAt ((R.isOpen_regularSet.preimage hq).mem_nhds hg)
    change Tendsto θG (𝓝 (q p)) (𝓝 (θG (q p)))
    rw [← P.finiteCentralCover.isLocalHomeomorph.map_nhds_eq p]
    exact tendsto_map'_iff.mpr hcomp
  let Θ := θG ∘ e
  refine ⟨Θ, ⟨hθGc.comp e.continuous.continuousOn (fun d hd => hd), ?_⟩, ?_⟩
  · suffices htest : ∀ f ∈ TestFunction R (1 : R.splitComponent →* ℂˣ),
        Integrable (fun g : R.zeroGroup => f (g : G) * Θ g) μ ∧
          HasTraceOn π.action R.zeroGroup μ f (∫ g : R.zeroGroup, f (g : G) * Θ g ∂μ) from
      ⟨fun f hf => (htest f hf).1, fun f hf => (htest f hf).2⟩
    intro f hf
    obtain ⟨hfs, hfc⟩ := (R.mem_testFunction_of_fullSlice P.target_zeroGroup
      P.target_lieSplitComponent).mp hf
    let fD := fun d => ∫ z, f (q (d, z)) * (χ z : ℂ) ∂τ
    have hfD : fD ∈ TestFunction P.derivedGroup (1 : P.derivedGroup.splitComponent →* ℂˣ) :=
      P.weightedTorusAverage_mem_testFunction τ hf χ hχcont
    let weight : commutator G × centreIdentityComponent G → ℂ :=
      fun p => f (q p) * (χ p.2 : ℂ)
    have hweightc : Continuous weight := (hfs.continuous.comp hq).mul (hχc.comp continuous_snd)
    have hfqK : HasCompactSupport (f ∘ q) := by
      refine HasCompactSupport.intro (P.finiteCentralCover.isProperMap.isCompact_preimage hfc)
        (fun p hp => ?_)
      change f (q p) = 0
      exact image_eq_zero_of_notMem_tsupport (show q p ∉ tsupport f from hp)
    have hweightK : HasCompactSupport weight := by
      change HasCompactSupport ((f ∘ q) * fun p => (χ p.2 : ℂ))
      exact hfqK.mul_right
    have hθprod : LocallyIntegrable (θ ∘ Prod.fst) m := by
      apply locallyIntegrable_iff.mpr
      intro K hK
      let L := Prod.fst '' K
      have hL : IsCompact L := hK.image continuous_fst
      have hI : Integrable (L.indicator θ) mD :=
        ((hθD.congr hθae.symm).integrableOn_isCompact hL).integrable_indicator hL.measurableSet
      refine (hI.comp_fst τ).integrableOn.congr_fun (fun p hp => ?_) hK.measurableSet
      exact indicator_of_mem (mem_image_of_mem Prod.fst hp) θ
    have hψf : Integrable (fun p => ψ p * f (q p)) m := by
      refine (hθprod.integrable_smul_left_of_hasCompactSupport hweightc hweightK).congr
        (ae_of_all _ fun p => ?_)
      change (f (q p) * (χ p.2 : ℂ)) * θ p.1 = ((χ p.2 : ℂ) * θ p.1) * f (q p)
      exact mul_rotate _ _ _
    have hIk (k : q.ker) : Integrable (fun p => ψ ((k : _) * p) * f (q p)) m := by
      refine ((measurePreserving_mul_left m (k : _)).integrable_comp_of_integrable hψf).congr
        (ae_of_all _ fun p => ?_)
      have hk : q (k : _) = 1 := k.property
      change ψ ((k : _) * p) * f (q ((k : _) * p)) = ψ ((k : _) * p) * f (q p)
      rw [map_mul, hk, one_mul]
    have hIavg : Integrable (fun p => kernelAverage q ψ p * f (q p)) m := by
      simp only [kernelAverage, mul_assoc, Finset.sum_mul]
      exact (integrable_finsetSum _ fun k _ => hIk k).const_mul _
    have hIΘG : Integrable (fun g => f g * θG g) mG := by
      apply (hqμ.integrable_comp ((hfs.continuous.measurable.mul hθGm).aestronglyMeasurable)).mp
      refine hIavg.congr (ae_of_all _ fun p => ?_)
      change kernelAverage q ψ p * f (q p) = f (q p) * θG (q p)
      rw [hdesc, mul_comm]
    have hIΘ : Integrable (fun g : R.zeroGroup => f (g : G) * Θ g) μ :=
      e.toHomeomorph.measurableEmbedding.integrable_map_iff.mp hIΘG
    refine ⟨hIΘ, ?_⟩
    obtain ⟨A, hA, ht, hI⟩ := hΘD.2.2 fD hfD
    change π.Space →L[ℂ] π.Space at A
    have htrace : operatorTrace A = ∫ g : R.zeroGroup, f (g : G) * Θ g ∂μ := by
      calc
        _ = ∫ d : P.derivedGroup.zeroGroup, fD (d : commutator G) * ΘD d ∂ν := ht
        _ = ∫ d, fD d * θD d ∂mD := by
          have h := eD.toHomeomorph.measurableEmbedding.integral_map (μ := ν)
            (fun d => fD d * θD d)
          change (∫ d, fD d * θD d ∂mD) =
            ∫ d : P.derivedGroup.zeroGroup, fD (eD d) * ΘD (eD.symm (eD d)) ∂ν at h
          change (∫ d : P.derivedGroup.zeroGroup, fD (eD d) * ΘD d ∂ν) =
            ∫ d, fD d * θD d ∂mD
          simpa only [eD.symm_apply_apply] using h.symm
        _ = ∫ d, fD d * θ d ∂mD := integral_congr_ae
          (hθae.symm.mono fun d hd => congrArg (fD d * ·) hd)
        _ = ∫ p, ψ p * f (q p) ∂m := by
          rw [integral_prod _ hψf]
          refine integral_congr_ae (ae_of_all _ fun d => ?_)
          change (∫ z, f (q (d, z)) * (χ z : ℂ) ∂τ) * θ d = _
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          exact mul_rotate _ _ _
        _ = ∫ p, kernelAverage q ψ p * f (q p) ∂m :=
          (integral_kernelAverage_smul q m ψ f hψf).symm
        _ = ∫ p, f (q p) * θG (q p) ∂m := integral_congr_ae
          (ae_of_all _ fun p => by
            change kernelAverage q ψ p * f (q p) = f (q p) * θG (q p)
            rw [hdesc, mul_comm])
        _ = ∫ g, f g * θG g ∂mG := by
          rw [← hpush]
          exact (integral_map hq.measurable.aemeasurable
            (hpush.symm ▸ hIΘG.aestronglyMeasurable)).symm
        _ = _ := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ) _
    refine ⟨A, hA, htrace, fun x => ?_⟩
    have hx := integrable_testFunction_action π μ ⟨f, hf⟩ x
    let U : G → π.Space := fun g => f g • π.action g x
    have hU : Integrable U mG := e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr hx
    have hUq : Integrable (fun p => U (q p)) m := hqμ.integrable_comp_of_integrable hU
    refine ⟨hx, ?_⟩
    calc
      A x = ∫ d : P.derivedGroup.zeroGroup, fD (d : commutator G) •
          π.action ((d : commutator G) : G) x ∂ν := (hI x).2
      _ = ∫ d, fD d • π.action (d : G) x ∂mD :=
        (eD.toHomeomorph.measurableEmbedding.integral_map (μ := ν)
          (fun d => fD d • π.action (d : G) x)).symm
      _ = ∫ p, U (q p) ∂m := by
        rw [integral_prod _ hUq]
        refine integral_congr_ae (ae_of_all _ fun d => ?_)
        change (∫ z, f (q (d, z)) * (χ z : ℂ) ∂τ) • π.action (d : G) x = _
        rw [← integral_smul_const]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change (f (q (d, z)) * (χ z : ℂ)) • π.action (d : G) x =
          f (q (d, z)) • π.action (q (d, z)) x
        rw [action_product hχ, mul_smul]
        rfl
      _ = ∫ g, U g ∂mG := by
        rw [← hpush]
        exact (integral_map hq.measurable.aemeasurable (hpush.symm ▸ hU.aestronglyMeasurable)).symm
      _ = _ := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ) _
  · intro d z hd
    change θG (q (eD d, z)) = (χ z : ℂ) * ΘD d
    rw [hreg (eD d, z) ((P.regular_iff _ _).mpr hd)]
    change (χ z : ℂ) * θ (eD d) = _
    rw [show θ (eD d) = θD (eD d) from hθr hd]
    simp only [θD, Function.comp_apply, eD.symm_apply_apply]

end Langlands.RealReductive.CompactCentreDerivedProduct
