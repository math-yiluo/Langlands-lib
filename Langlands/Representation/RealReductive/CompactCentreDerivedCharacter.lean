import Langlands.Representation.RealReductive.CompactCentreDerivedCartanFormula
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped BigOperators ContDiff Manifold Topology

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hfst : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ) := contDiff_fst
  exact (hfst.mul contDiff_snd).contMDiff

section KernelAverage

variable {H G : Type*} [Group H] [Group G]

private def kernelAverage (q : H →* G) [Fintype q.ker] (ψ : H → ℂ) (x : H) : ℂ :=
  (Fintype.card q.ker : ℂ)⁻¹ * ∑ k : q.ker, ψ ((k : H) * x)

private theorem kernelAverage_eq_of_map_eq {q : H →* G} [Fintype q.ker]
    (ψ : H → ℂ) {x y : H} (h : q x = q y) : kernelAverage q ψ x = kernelAverage q ψ y := by
  let k : q.ker := ⟨y * x⁻¹, by change q (y * x⁻¹) = 1; simp [h]⟩
  have hy : y = (k : H) * x := by simp [k]
  rw [hy]
  unfold kernelAverage
  congr 1
  simpa only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc] using
    (Equiv.sum_comp (Equiv.mulRight k) (fun j : q.ker => ψ ((j : H) * x))).symm

variable [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

private theorem integral_kernelAverage_smul {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] (q : H →* G) [Fintype q.ker]
    (m : Measure H) [m.IsMulLeftInvariant] (ψ : H → ℂ) (U : G → B)
    (hi : Integrable (fun x => ψ x • U (q x)) m) :
    (∫ x, kernelAverage q ψ x • U (q x) ∂m) = ∫ x, ψ x • U (q x) ∂m := by
  let F (k : q.ker) (x : H) := ψ ((k : H) * x) • U (q x)
  have hF (k : q.ker) : F k = (fun x => ψ x • U (q x)) ∘ ((k : H) * ·) := by
    funext x
    have hk : q (k : H) = 1 := k.property
    simp [F, hk]
  have hFi (k : q.ker) : Integrable (F k) m := by
    rw [hF]
    exact (measurePreserving_mul_left m (k : H)).integrable_comp_of_integrable hi
  have hFn (k : q.ker) : (∫ x, F k x ∂m) = ∫ x, ψ x • U (q x) ∂m := by
    rw [hF]
    exact integral_mul_left_eq_self (fun x => ψ x • U (q x)) (k : H)
  have hc : (Fintype.card q.ker : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [kernelAverage, mul_smul, Finset.sum_smul]
  change (∫ x, (Fintype.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, F k x ∂m) = _
  rw [integral_smul, integral_finsetSum _ (fun k _ => hFi k)]
  simp_rw [hFn]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

end KernelAverage

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : CompactCentreDerivedProduct R)

private theorem exists_descendedTest [Fintype (derivedCentreMultiplication G).ker]
    (ψ : commutator G × centreIdentityComponent G → ℂ)
    (hs : letI := moduleNormedRing 𝔸
          letI := moduleNormedAlgebra 𝔸
          letI := P.derivedGroup.expChartedSpace
          letI := P.centralTorus.expChartedSpace
          ContMDiff (𝓘(ℝ, P.derivedGroup.lieAlgebra).prod 𝓘(ℝ, P.centralTorus.lieAlgebra))
            𝓘(ℝ, ℂ) ∞ ψ)
    (hc : HasCompactSupport ψ) (χ : R.splitComponent →* ℂˣ) :
    ∃ f ∈ TestFunction R χ, ∀ p : commutator G × centreIdentityComponent G,
      f (derivedCentreMultiplication G p) = kernelAverage (derivedCentreMultiplication G) ψ p := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := P.derivedGroup.expChartedSpace
  let := P.centralTorus.expChartedSpace
  let := P.derivedGroup.lieGroup ∞
  let := P.centralTorus.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let q := derivedCentreMultiplication G
  let lift (g : G) := (P.finiteCentralCover.surjective g).choose
  have hlift (g : G) : q (lift g) = g := (P.finiteCentralCover.surjective g).choose_spec
  let f (g : G) := kernelAverage q ψ (lift g)
  have hf (p : commutator G × centreIdentityComponent G) : f (q p) = kernelAverage q ψ p :=
    kernelAverage_eq_of_map_eq ψ (hlift (q p))
  refine ⟨f, (R.mem_testFunction_of_fullSlice P.target_zeroGroup P.target_lieSplitComponent).mpr
    ⟨P.smooth_descent f ?_, ?_⟩, hf⟩
  · have hcomp : f ∘ q = kernelAverage q ψ := funext hf
    change ContMDiff _ _ _ (f ∘ q)
    rw [hcomp]
    exact contMDiff_const.mul (contMDiff_finsetSum fun k _ =>
      hs.comp (contMDiff_const.mul contMDiff_id))
  · refine HasCompactSupport.intro (hc.image P.finiteCentralCover.isLocalHomeomorph.continuous)
      (fun g hg => ?_)
    have hzero (k : q.ker) : ψ ((k : commutator G × centreIdentityComponent G) * lift g) = 0 := by
      by_contra hn
      apply hg
      refine ⟨k * lift g, subset_tsupport _ hn, ?_⟩
      have hk : q (k : commutator G × centreIdentityComponent G) = 1 := k.property
      change q ((k : commutator G × centreIdentityComponent G) * lift g) = g
      rw [map_mul, hk, one_mul, hlift]
    simp [f, kernelAverage, hzero]

variable [MeasurableSpace (centreIdentityComponent G)]

/-- The torus average weighted by the inverse of the central character. -/
def derivedCharacterAverage (τ : Measure (centreIdentityComponent G))
    (χ : centreIdentityComponent G →* ℂˣ) (Θ : R.zeroGroup → ℂ)
    (d : P.derivedGroup.zeroGroup) : ℂ :=
  ∫ z, (↑((χ z)⁻¹) : ℂ) * Θ (P.zeroGroupMultiplication (d, z)) ∂τ

omit [MeasurableSpace (centreIdentityComponent G)] in
private theorem central_mul_product (z : centreIdentityComponent G) (d : commutator G)
    (z' : centreIdentityComponent G) :
    (z : G) * derivedCentreMultiplication G (d, z') =
      derivedCentreMultiplication G (d, z * z') := by
  have hcomm := Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center z.property) (d : G)
  simp only [derivedCentreMultiplication_apply, Subgroup.coe_mul, ← mul_assoc, hcomm]

section Measure

variable [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {τ : Measure (centreIdentityComponent G)} [IsProbabilityMeasure τ]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
  {χ : centreIdentityComponent G →* ℂˣ} {Θ : R.zeroGroup → ℂ}

/-- On the regular set the weighted average is the ambient character on the derived slice. -/
theorem derivedCharacterAverage_eq_of_isRegular
    (hΘ : IsRegularCharacterFunction π (1 : R.splitComponent →* ℂˣ) μ Θ)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x)
    (d : P.derivedGroup.zeroGroup) (hd : P.derivedGroup.IsRegular (d : commutator G)) :
    P.derivedCharacterAverage τ χ Θ d = Θ (P.derivedSliceInclusion d) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hcov (z : centreIdentityComponent G) :
      Θ (P.zeroGroupMultiplication (d, z)) = (χ z : ℂ) * Θ (P.derivedSliceInclusion d) := by
    let e := R.fullSliceEquiv P.target_zeroGroup
    let g : G := P.derivedSliceInclusion d
    have hreg : ∀ g, R.IsRegular g → R.IsRegular ((z : G) * g) := by
      intro g hg
      obtain ⟨⟨d', z'⟩, rfl⟩ := P.finiteCentralCover.surjective g
      rw [central_mul_product]
      exact (P.regular_iff d' (z * z')).mpr ((P.regular_iff d' z').mp hg)
    have he : e.symm ((z : G) * g) = P.zeroGroupMultiplication (d, z) := by
      apply Subtype.ext
      simpa only [e, RealReductiveGroup.coe_fullSliceEquiv_symm, g,
        coe_derivedSliceInclusion, derivedCentreMultiplication_apply, Subgroup.coe_one, mul_one,
        mul_one, coe_zeroGroupMultiplication] using central_mul_product z (d : commutator G) 1
    have h := R.fullSliceCharacter_mul P.target_zeroGroup P.target_lieSplitComponent
      hΘ (z : G) (χ z : ℂ) (hχ z) hreg g ((P.isRegular_derivedSliceInclusion d).mpr hd)
    change Θ (e.symm ((z : G) * g)) = (χ z : ℂ) * Θ (e.symm (e (P.derivedSliceInclusion d))) at h
    rwa [he, e.symm_apply_apply] at h
  rw [derivedCharacterAverage]
  have havg (z : centreIdentityComponent G) :
      (↑((χ z)⁻¹) : ℂ) * Θ (P.zeroGroupMultiplication (d, z)) = Θ (P.derivedSliceInclusion d) := by
    rw [hcov, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  simp_rw [havg]
  simp

variable [BorelSpace (centreIdentityComponent G)]
  [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
  {ν : Measure P.derivedGroup.zeroGroup} [ν.IsHaarMeasure] [τ.IsHaarMeasure]

/-- Restriction to the derived action carries the torus-averaged character. -/
theorem isRegularCharacterFunction_restrict
    (hμ : (ν.prod τ).map P.zeroGroupMultiplication = μ)
    (hΘ : IsRegularCharacterFunction π (1 : R.splitComponent →* ℂˣ) μ Θ)
    (hχcont : Continuous χ)
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x) :
    IsRegularCharacterFunction (π.restrict (commutator G))
      (1 : P.derivedGroup.splitComponent →* ℂˣ) ν (P.derivedCharacterAverage τ χ Θ) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := P.derivedGroup.expChartedSpace
  let := P.centralTorus.expChartedSpace
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let : SecondCountableTopology (commutator G) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (centreIdentityComponent G) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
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
  let liftSlice := Prod.map (eD : P.derivedGroup.zeroGroup → commutator G)
    (id : centreIdentityComponent G → centreIdentityComponent G)
  have hlift : Measurable liftSlice := eD.continuous.measurable.prodMap measurable_id
  have hq : Continuous q := P.finiteCentralCover.isLocalHomeomorph.continuous
  have hpush : m.map q = mG := by
    have he : Measurable (e : R.zeroGroup → G) := e.continuous.measurable
    have hmap := Measure.map_prod_map ν τ eD.continuous.measurable measurable_id
    rw [Measure.map_id] at hmap
    change ((ν.map eD).prod τ).map q = μ.map e
    rw [show (ν.map eD).prod τ = (ν.prod τ).map liftSlice from hmap,
      Measure.map_map hq.measurable hlift]
    change (ν.prod τ).map (e ∘ P.zeroGroupMultiplication) = μ.map e
    rw [← Measure.map_map he P.continuous_zeroGroupMultiplication.measurable, hμ]
  let θ : G → ℂ := Θ ∘ e.symm
  have hθ : LocallyIntegrable θ mG :=
    R.locallyIntegrable_fullSliceCharacter P.target_zeroGroup P.target_lieSplitComponent hΘ
  have hqμ : MeasurePreserving q m mG := ⟨hq.measurable, hpush⟩
  have hθq : LocallyIntegrable (θ ∘ q) m := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have hKq := hK.image hq
    have hI := hqμ.integrable_comp_of_integrable
      ((hθ.integrableOn_isCompact hKq).integrable_indicator hKq.measurableSet)
    refine hI.integrableOn.congr_fun (fun x hx => ?_) hK.measurableSet
    exact indicator_of_mem (mem_image_of_mem q hx) θ
  have hreg (d : P.derivedGroup.zeroGroup) (hd : P.derivedGroup.IsRegular (d : commutator G)) :
      P.derivedCharacterAverage τ χ Θ d = Θ (P.derivedSliceInclusion d) :=
    P.derivedCharacterAverage_eq_of_isRegular hΘ hχ d hd
  have hcontin : ContinuousOn (P.derivedCharacterAverage τ χ Θ)
      {d | P.derivedGroup.IsRegular (d : commutator G)} :=
    (hΘ.1.comp P.continuous_derivedSliceInclusion.continuousOn
      (fun d hd => (P.isRegular_derivedSliceInclusion d).mpr hd)).congr hreg
  suffices htest : ∀ f ∈ TestFunction P.derivedGroup (1 : P.derivedGroup.splitComponent →* ℂˣ),
      Integrable (fun d : P.derivedGroup.zeroGroup => f (d : commutator G) *
        P.derivedCharacterAverage τ χ Θ d) ν ∧
      HasTraceOn (π.restrict (commutator G)).action P.derivedGroup.zeroGroup ν f
        (∫ d : P.derivedGroup.zeroGroup, f (d : commutator G) *
          P.derivedCharacterAverage τ χ Θ d ∂ν) from
    ⟨hcontin, fun f hf => (htest f hf).1, fun f hf => (htest f hf).2⟩
  intro f hf
  obtain ⟨hfs, hfc⟩ :=
    (P.derivedGroup.mem_testFunction_of_fullSlice P.derived_zeroGroup P.derived_lieSplitComponent).mp hf
  let ψ (p : commutator G × centreIdentityComponent G) := f p.1 * (↑((χ p.2)⁻¹) : ℂ)
  have hψs : ContMDiff (𝓘(ℝ, P.derivedGroup.lieAlgebra).prod 𝓘(ℝ, P.centralTorus.lieAlgebra))
      𝓘(ℝ, ℂ) ∞ ψ :=
    (hfs.comp contMDiff_fst).mul ((P.smooth_torus_character χ⁻¹ hχcont.inv).comp contMDiff_snd)
  have hψc : HasCompactSupport ψ := by
    let : CompactSpace (centreIdentityComponent G) := P.torus_compact
    refine HasCompactSupport.intro (hfc.prod isCompact_univ) (fun p hp => ?_)
    have hp' : p.1 ∉ tsupport f := fun h => hp ⟨h, mem_univ _⟩
    simp [ψ, image_eq_zero_of_notMem_tsupport hp']
  obtain ⟨F, hF, hFq⟩ := P.exists_descendedTest ψ hψs hψc (1 : R.splitComponent →* ℂˣ)
  have hψθ : Integrable (fun p => ψ p * θ (q p)) m :=
    hθq.integrable_smul_left_of_hasCompactSupport hψs.continuous hψc
  have hcollapse (d : commutator G) :
      (∫ z, ψ (d, z) * θ (q (d, z)) ∂τ) = f d * P.derivedCharacterAverage τ χ Θ (eD.symm d) := by
    rw [derivedCharacterAverage, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [show θ (q (d, z)) = Θ (P.zeroGroupMultiplication (eD.symm d, z)) from rfl]
    exact mul_assoc _ _ _
  have hψθD : Integrable (fun d : commutator G =>
      f d * P.derivedCharacterAverage τ χ Θ (eD.symm d)) mD := by
    simpa only [hcollapse] using hψθ.integral_prod_left
  refine ⟨?_, ?_⟩
  · have hI := eD.toHomeomorph.measurableEmbedding.integrable_map_iff.mp hψθD
    change Integrable (fun d : P.derivedGroup.zeroGroup =>
      f (eD d) * P.derivedCharacterAverage τ χ Θ (eD.symm (eD d))) ν at hI
    simp only [eD.symm_apply_apply] at hI
    exact hI
  · obtain ⟨T, hT, ht, hI⟩ := hΘ.2.2 F hF
    have hψInt : (∫ p, ψ p * θ (q p) ∂m) =
        ∫ d : P.derivedGroup.zeroGroup,
          f (d : commutator G) * P.derivedCharacterAverage τ χ Θ d ∂ν := by
      rw [integral_prod _ hψθ]
      simp_rw [hcollapse]
      have h := eD.toHomeomorph.measurableEmbedding.integral_map (μ := ν)
        (fun d => f d * P.derivedCharacterAverage τ χ Θ (eD.symm d))
      change (∫ d, f d * P.derivedCharacterAverage τ χ Θ (eD.symm d) ∂mD) =
        ∫ d : P.derivedGroup.zeroGroup, f (eD d) * P.derivedCharacterAverage τ χ Θ (eD.symm (eD d)) ∂ν at h
      simp only [eD.symm_apply_apply] at h
      exact h
    have htrace : operatorTrace T = (∫ p, ψ p * θ (q p) ∂m) := by
      rw [ht]
      calc
        _ = ∫ g, F g * θ g ∂mG := by
          have h := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ) (fun g => F g * θ g)
          change (∫ g, F g * θ g ∂mG) =
            ∫ g : R.zeroGroup, F (e g) * Θ (e.symm (e g)) ∂μ at h
          simp only [e.symm_apply_apply] at h
          exact h.symm
        _ = ∫ p, F (q p) * θ (q p) ∂m := by
          rw [← hpush]
          apply integral_map hq.measurable.aemeasurable
          rw [hpush]
          have hFc := (R.mem_testFunction_of_fullSlice P.target_zeroGroup P.target_lieSplitComponent).mp hF
          exact (hθ.integrable_smul_left_of_hasCompactSupport hFc.1.continuous hFc.2).aestronglyMeasurable
        _ = ∫ p, kernelAverage q ψ p * θ (q p) ∂m :=
          integral_congr_ae (ae_of_all _ fun p => congrArg (· * θ (q p)) (hFq p))
        _ = _ := integral_kernelAverage_smul q m ψ θ hψθ
    refine ⟨T, hT, htrace.trans hψInt, fun x => ?_⟩
    refine ⟨integrable_testFunction_action (π.restrict (commutator G)) ν ⟨f, hf⟩ x, ?_⟩
    change π.Space at x
    let act (g : G) : π.Space := π.action g x
    let actD (d : commutator G) : π.Space := π.action (d : G) x
    have hact (p : commutator G × centreIdentityComponent G) : ψ p • act (q p) = f p.1 • actD p.1 := by
      obtain ⟨d, z⟩ := p
      change (f d * (↑((χ z)⁻¹) : ℂ)) • π.action ((d : G) * (z : G)) x = f d • π.action (d : G) x
      rw [map_mul, mul_apply_eq_comp, hχ, map_smul, smul_smul, mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hψπ : Integrable (fun p => ψ p • act (q p)) m := by
      have hc : Continuous (fun p => act (q p)) :=
        π.continuous_action.comp (hq.prodMk continuous_const)
      exact (hψs.continuous.smul hc).integrable_of_hasCompactSupport hψc.smul_right
    have hFπ : Integrable (fun g => F g • act g) mG :=
      e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr (hI x).1
    calc
      T x = ∫ g : R.zeroGroup, F (g : G) • act (g : G) ∂μ := (hI x).2
      _ = ∫ g, F g • act g ∂mG :=
        (e.toHomeomorph.measurableEmbedding.integral_map (μ := μ) (fun g => F g • act g)).symm
      _ = ∫ p, F (q p) • act (q p) ∂m := by
        rw [← hpush]
        exact integral_map hq.measurable.aemeasurable (hpush.symm ▸ hFπ.aestronglyMeasurable)
      _ = ∫ p, kernelAverage q ψ p • act (q p) ∂m :=
        integral_congr_ae (ae_of_all _ fun p => congrArg (· • act (q p)) (hFq p))
      _ = ∫ p, ψ p • act (q p) ∂m := integral_kernelAverage_smul q m ψ act hψπ
      _ = ∫ d, f d • actD d ∂mD := by
        simp_rw [hact] at hψπ ⊢
        rw [integral_prod _ hψπ]
        simp only [integral_const, probReal_univ, one_smul]
      _ = ∫ d : P.derivedGroup.zeroGroup, f (d : commutator G) • actD (d : commutator G) ∂ν :=
        eD.toHomeomorph.measurableEmbedding.integral_map (μ := ν) (fun d => f d • actD d)

end Measure

end Langlands.RealReductive.CompactCentreDerivedProduct
