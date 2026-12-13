import Langlands.Representation.RealReductive.RegularCartanOrbitalMeasureStatement
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # The centralizer quotient via the split subgroup of a Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
open RealReductiveGroup Set _root_.Topology
open scoped NNReal ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

namespace ParabolicPair

variable (P : ParabolicPair R)

theorem splitPartSlice_mem_splitZeroPart (y : P.splitPartSlice) : y.val.toAdd ∈ P.splitZeroPart :=
  (R.mem_lieZeroGroup_iff_exp _).mpr (P.splitSliceExp y).2

private def splitSliceHom : P.splitPartSlice →* R.zeroGroup where
  toFun := P.splitSliceExp
  map_one' := Subtype.ext (congrArg (fun z : P.leviSubgroup => (z : G)) P.splitPartExp_zero)
  map_mul' x y := Subtype.ext (congrArg (fun z : P.leviSubgroup => (z : G)) (P.splitPartExp_add x.val.toAdd y.val.toAdd))

private theorem closedEmbedding_splitSlice : IsClosedEmbedding P.splitSliceHom := by
  have := R.t2Space
  have h : IsClosedEmbedding (fun y : P.splitPartSlice => ((1 : P.zeroLeviSubgroup), y)) := by
    refine ⟨isEmbedding_prodMkRight _, ?_⟩
    rw [show range (fun y : P.splitPartSlice => ((1 : P.zeroLeviSubgroup), y)) =
        Prod.fst ⁻¹' ({1} : Set P.zeroLeviSubgroup) from by
      ext ⟨x, y⟩
      simp [eq_comm]]
    exact isClosed_singleton.preimage continuous_fst
  have he : (P.splitSliceHom : P.splitPartSlice → R.zeroGroup) =
      Subtype.val ∘ P.leviSliceCoordinates ∘ (fun y => (1, y)) := by
    funext y
    apply Subtype.ext
    exact (one_mul (P.splitPartExp y.val.toAdd : G)).symm
  rw [he]
  exact P.isClosed_leviSlice.isClosedEmbedding_subtypeVal.comp
    (P.leviSliceCoordinates.toHomeomorph.isClosedEmbedding.comp h)

private def splitSliceEquiv : P.splitPartSlice ≃ₜ* P.splitSliceHom.range where
  toMulEquiv := MonoidHom.ofInjective P.closedEmbedding_splitSlice.injective
  continuous_toFun := P.continuous_splitSliceExp.subtype_mk _
  continuous_invFun := by
    let e := MonoidHom.ofInjective P.closedEmbedding_splitSlice.injective
    apply P.closedEmbedding_splitSlice.isEmbedding.continuous_iff.mpr
    change Continuous ((P.splitSliceHom : P.splitPartSlice → R.zeroGroup) ∘ e.symm)
    rw [show (P.splitSliceHom : P.splitPartSlice → R.zeroGroup) ∘ e.symm = Subtype.val from
      funext fun a => congrArg Subtype.val (e.apply_symm_apply a)]
    exact continuous_subtype_val

private theorem splitSliceHom_range_le_centralizer {γ : R.zeroGroup}
    (hγ : (γ : G) ∈ P.leviSubgroup) :
    P.splitSliceHom.range ≤ twistedCentralizer (MonoidHom.id R.zeroGroup) γ := by
  rw [twistedCentralizer_id]
  rintro _ ⟨y, rfl⟩
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  exact Subtype.ext ((P.commute_splitPartExp ⟨_, hγ⟩ y.val.toAdd).map P.leviSubgroup.subtype).symm.eq

private theorem compact_split_centralizer_quotient (hI : R.IsInnerType)
    (hh : R.IsThetaStableCartan 𝔥)
    (hs : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {Z : Subgroup R.zeroGroup} (hc : IsClosed (Z : Set R.zeroGroup))
    (ha : P.splitSliceHom.range ≤ Z)
    (hn : Z ≤ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    CompactSpace (LeftQuotient (P.splitSliceHom.range.subgroupOf Z)) := by
  let E := P.splitSliceHom.range.subgroupOf Z
  let N := Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
  let W := R.cartanWeylGroup 𝔥
  have : Finite W := R.finite_cartanWeylGroup_of_innerType hI hh.1
  let T := P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)
  have hL := P.leviGroup_isInnerType adjointTorusCentralizerStatement hI
  have ht : IsCompact (T : Set P.leviGroup.zeroGroup) :=
    isCompact_cartanSubgroup_of_isEllipticCartan hL (P.leviCartan_isElliptic hh hs)
  let C := ⋃ q : W, (fun t => (P.leviZeroInclusion t)⁻¹ * ((q.out : N) : R.zeroGroup)⁻¹) ''
    (T : Set P.leviGroup.zeroGroup)
  have hC : IsCompact C := isCompact_iUnion fun q => ht.image
    (P.continuous_leviZeroInclusion.inv.mul continuous_const)
  have hC' : IsCompact ((Subtype.val : Z → R.zeroGroup) ⁻¹' C) :=
    hc.isClosedEmbedding_subtypeVal.isCompact_preimage hC
  refine ⟨?_⟩
  rw [← Set.eq_univ_of_forall (s := leftQuotientMap E '' ((Subtype.val : Z → R.zeroGroup) ⁻¹' C))
    (by
      intro p
      induction p using Quotient.inductionOn with
      | h z =>
        let w : N := ⟨z.val⁻¹, hn (Z.inv_mem z.2)⟩
        let q : W := QuotientGroup.mk w
        have hq : q.out⁻¹ * w ∈ (R.cartanSubgroup 𝔥).subgroupOf N :=
          QuotientGroup.eq.mp (Quotient.out_eq' q)
        obtain ⟨⟨t, y⟩, he⟩ := (P.cartanLeviSplitEquiv hh hs).surjective ⟨_, hq⟩
        have he' : P.leviZeroInclusion t * P.splitSliceExp y =
            ((q.out : N) : R.zeroGroup)⁻¹ * z.val⁻¹ := congrArg Subtype.val he
        let a : Z := ⟨P.splitSliceExp y, ha ⟨y, rfl⟩⟩
        refine ⟨a * z, ?_, ?_⟩
        · refine Set.mem_iUnion.mpr ⟨q, t, t.2, ?_⟩
          change (P.leviZeroInclusion t)⁻¹ * ((q.out : N) : R.zeroGroup)⁻¹ = P.splitSliceExp y * z.val
          rw [mul_inv_eq_iff_eq_mul.mp he'.symm, mul_assoc (P.leviZeroInclusion t), inv_mul_cancel_left]
        · apply Quotient.sound
          apply QuotientGroup.rightRel_apply.mpr
          change z * (a * z)⁻¹ ∈ E
          rw [mul_inv_rev, mul_inv_cancel_left]
          exact E.inv_mem (show a ∈ E from ⟨y, rfl⟩))]
  exact hC'.image (leftQuotient_isOpenQuotientMap E).continuous

section Product

open private leftQuotientMap_mul_of_mem from Langlands.Analysis.Local.QuotientCentralFactorProduct

/-- Remove a commuting factor from a product formula for Haar measure. -/
private theorem map_product_of_split
    {B M Y X : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace X]
    (H : Subgroup B) [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (hH : IsClosed (H : Set B)) (j : M → B) (k : X → B) (a : Y → H)
    (hj : Measurable j) (hk : Measurable k) (ha : Measurable a)
    (hcomm : ∀ m y, Commute (j m) (a y : B))
    {μ : Measure B} [μ.IsHaarMeasure] {μH : Measure H} [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    {ν : Measure (LeftQuotient H)} (hν : IsCompatible H μ μH ν)
    (μM : Measure M) (μY : Measure Y) [SFinite μY] (ρ : Measure X) [SFinite ρ]
    (hY : μY.map a = μH) (c : ℝ≥0∞)
    (hmap : (μM.prod (μY.prod ρ)).map (fun p => j p.1 * (a p.2.1 : B) * k p.2.2) = c • μ) :
    (μM.prod ρ).map (fun p => leftQuotientMap H (j p.1 * k p.2)) = c • ν := by
  have := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨r, -, hr, -⟩ := exists_continuous_isNormalizingFunction H hH μH
  let φ : M × (Y × X) → B := fun p => j p.1 * (a p.2.1 : B) * k p.2.2
  have hφ : Measurable φ := ((hj.comp measurable_fst).mul
    ((continuous_subtype_val : Continuous (Subtype.val : H → B)).measurable.comp (ha.comp (measurable_fst.comp measurable_snd)))).mul
      (hk.comp (measurable_snd.comp measurable_snd))
  let ψ : M × X → LeftQuotient H := fun p => leftQuotientMap H (j p.1 * k p.2)
  have hq : Measurable (leftQuotientMap H) := (leftQuotient_isOpenQuotientMap H).continuous.measurable
  have hψ : Measurable ψ := hq.comp ((hj.comp measurable_fst).mul (hk.comp measurable_snd))
  change (μM.prod (μY.prod ρ)).map φ = c • μ at hmap
  change (μM.prod ρ).map ψ = _
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let F : B → ℝ≥0∞ := fun g => f (leftQuotientMap H g) * r g
  have hF : Measurable F := (hf.comp hq).mul hr.measurable
  have hFφ : Measurable fun p => F (φ p) := hF.comp hφ
  rw [lintegral_map hf hψ, lintegral_smul_measure,
    hν.lintegral_eq_lintegral_mul_comp hH hr hf]
  change _ = c • ∫⁻ g, F g ∂μ
  rw [← lintegral_smul_measure, ← hmap, lintegral_map hF hφ,
    lintegral_prod (fun p => f (ψ p)) (hf.comp hψ).aemeasurable, lintegral_prod _ hFφ.aemeasurable]
  refine lintegral_congr fun m => ?_
  rw [lintegral_prod_symm (fun yx => F (φ (m, yx)))
    (hFφ.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  refine lintegral_congr fun x => ?_
  let b := j m * k x
  have hb : Measurable fun s : H => (r (s.val * b) : ℝ≥0∞) :=
    hr.measurable.comp (continuous_subtype_val.mul_const b).measurable
  have he (y : Y) : φ (m, (y, x)) = (a y : B) * b := by
    change j m * (a y : B) * k x = _
    rw [(hcomm m y).eq, mul_assoc]
  simp only [F, he, leftQuotientMap_mul_of_mem]
  have hy : Measurable fun y => (r ((a y : B) * b) : ℝ≥0∞) := hb.comp ha
  rw [lintegral_const_mul _ hy, ← lintegral_map hb ha, hY, hr.lintegral_eq_one, mul_one]

end Product

/-- The compact intermediate quotient has finite positive mass. -/
private theorem map_projection_of_compact
    (L H : Subgroup R.zeroGroup) (hle : L ≤ H)
    (hLc : IsClosed (L : Set R.zeroGroup)) (hHc : IsClosed (H : Set R.zeroGroup))
    [CompactSpace (LeftQuotient (L.subgroupOf H))]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {μH : Measure H} [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    {μL : Measure L} [μL.IsHaarMeasure] [IsMulRightInvariant μL]
    {νH : Measure (LeftQuotient H)} {νL : Measure (LeftQuotient L)}
    (hνH : IsCompatible H μ μH νH) (hνL : IsCompatible L μ μL νL) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ νL.map (leftQuotientProjection hle) = c • νH := by
  let E := L.subgroupOf H
  let e : E ≃ₜ* L :=
    { toMulEquiv := Subgroup.subgroupOfEquivOfLe hle
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let : T2Space G := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  have hEc : IsClosed (E : Set H) := hLc.preimage continuous_subtype_val
  let : LocallyCompactSpace H := hHc.locallyCompactSpace
  let : LocallyCompactSpace L := hLc.locallyCompactSpace
  let : LocallyCompactSpace E := hEc.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology E := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace (LeftQuotient E) := borel _
  let : BorelSpace (LeftQuotient E) := ⟨rfl⟩
  let μE : Measure E := μL.map e.symm
  let : μE.IsHaarMeasure := e.symm.isHaarMeasure_map (μ := μL)
  let : IsMulRightInvariant μE := isMulRightInvariant_map e.symm μL
  have hμE : MeasurePreserving e μE μL := by
    refine ⟨e.continuous.measurable, ?_⟩
    change (μL.map (e.symm : L → E)).map (e : E → L) = μL
    have heM : Measurable (e : E → L) := e.continuous.measurable
    have hesM : Measurable (e.symm : L → E) := e.symm.continuous.measurable
    rw [Measure.map_map heM hesM,
      show (e : E → L) ∘ (e.symm : L → E) = id from funext e.apply_symm_apply, Measure.map_id]
  obtain ⟨νE, hνE⟩ := compatibleMeasureExists E hEc μH μE
  let : νE.Regular := hνE.regular
  have hfinite : νE univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  exact ⟨νE univ, Measure.measure_univ_ne_zero.mpr hνE.nonzero, hfinite,
    IsCompatible.map_leftQuotientProjection hle hHc hLc hμE hνH hνL hνE hfinite⟩

/-- The product formula on the split quotient followed by projection to the centralizer. -/
private theorem orbitalMeasure_of_compact_quotient (hI : R.IsInnerType)
    {γ : R.zeroGroup} (hle : P.splitSliceHom.range ≤ twistedCentralizer (MonoidHom.id R.zeroGroup) γ)
    [CompactSpace (LeftQuotient (P.splitSliceHom.range.subgroupOf
      (twistedCentralizer (MonoidHom.id R.zeroGroup) γ)))]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (measures : OrbitalMeasureData μ γ)
    (μL : Measure P.leviGroup.zeroGroup) [μL.IsHaarMeasure]
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      measures.quotient = c • (μL.prod (μN.prod R.maximalCompactHaar)).map
        (fun p => leftQuotientMap (twistedCentralizer (MonoidHom.id R.zeroGroup) γ)
          (P.leviZeroInclusion p.1 * P.nilradicalCompactMul p.2)) := by
  let L := P.leviGroup
  have : T2Space G := R.t2Space
  have : T2Space P.leviSubgroup := L.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have := R.secondCountableTopology
  have := L.locallyCompactSpace_zeroGroup
  have := L.secondCountableTopology_zeroGroup
  have := P.locallyCompactSpace_splitPartSlice
  have := P.secondCountableTopology_splitPartSlice
  let : MeasurableSpace P.splitPartSlice := borel _
  have : BorelSpace P.splitPartSlice := ⟨rfl⟩
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  have : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  have : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology R.maximalCompact :=
    TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
  let μA : Measure P.splitPartSlice := Measure.haar
  let κ := R.maximalCompactHaar
  -- The Haar measure of `⁰G` in the coordinates `⁰L × A₀ × N × K`.
  let μLsl := P.leviSliceProductMeasure (μL.map P.leviZeroSliceEquiv) μA
  have : IsHaarMeasure (μL.map P.leviZeroSliceEquiv) := P.leviZeroSliceEquiv.isHaarMeasure_map μL
  have : IsHaarMeasure μLsl := P.isHaarMeasure_leviSliceProductMeasure _ _
  obtain ⟨c₀, hc₀, hμ, -⟩ := P.exists_pos_eq_smul_map_inducingSliceCompactMul μ μLsl μN
  have mp1 : MeasurePreserving
      (fun q : L.zeroGroup × P.splitPartSlice =>
        P.leviSliceCoordinates (P.zeroLeviZeroGroupEquiv (P.leviZeroSliceEquiv q.1), q.2))
      (μL.prod μA) μLsl :=
    (P.measurePreserving_leviSliceCoordinates (μL.map P.leviZeroSliceEquiv) μA).comp
      ((P.leviZeroSliceEquiv.continuous.measurable.measurePreserving μL).prod
        (MeasurePreserving.id μA))
  have mp2 := (mp1.prod (MeasurePreserving.id μN)).prod (MeasurePreserving.id κ)
  have mp3 := (measurePreserving_prodAssoc (μL.prod μA) μN κ).symm.comp
    (measurePreserving_prodAssoc μL μA (μN.prod κ)).symm
  have mp := mp2.comp mp3
  have hφ : (fun p : L.zeroGroup × (P.splitPartSlice × (P.nilradicalSubgroup × R.maximalCompact)) =>
      P.leviZeroInclusion p.1 * P.splitSliceExp p.2.1 * P.nilradicalCompactMul p.2.2) =
      P.inducingSliceCompactMul ∘ (Prod.map (Prod.map (fun q : L.zeroGroup × P.splitPartSlice =>
        P.leviSliceCoordinates (P.zeroLeviZeroGroupEquiv (P.leviZeroSliceEquiv q.1), q.2)) id) id ∘
        (MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc.symm)) := by
    funext p
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_nilradicalCompactMul]
    exact (mul_assoc _ _ _).symm
  have hmap : (μL.prod (μA.prod (μN.prod κ))).map
      (fun p : L.zeroGroup × (P.splitPartSlice × (P.nilradicalSubgroup × R.maximalCompact)) =>
        P.leviZeroInclusion p.1 * P.splitSliceExp p.2.1 * P.nilradicalCompactMul p.2.2) =
      ((c₀ : ℝ≥0∞))⁻¹ • μ := by
    rw [hφ, ← Measure.map_map P.continuous_inducingSliceCompactMul.measurable mp.measurable,
      mp.map_eq, hμ, ENNReal.smul_def, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc₀.ne') ENNReal.coe_ne_top, one_smul]
  let H := P.splitSliceHom.range
  have hH : IsClosed (H : Set R.zeroGroup) := P.closedEmbedding_splitSlice.isClosed_range
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace (LeftQuotient H) := borel _
  have : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let μH : Measure H := μA.map P.splitSliceEquiv
  have : μH.IsHaarMeasure := P.splitSliceEquiv.isHaarMeasure_map μA
  have : IsMulRightInvariant μA := ⟨fun z => by
    rw [show (fun x : P.splitPartSlice => x * z) = fun x => z * x from funext fun x => mul_comm x z,
      map_mul_left_eq_self]⟩
  have : IsMulRightInvariant μH := isMulRightInvariant_map P.splitSliceEquiv μA
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μ μH
  have key := map_product_of_split H hH P.leviZeroInclusion P.nilradicalCompactMul
    P.splitSliceEquiv P.continuous_leviZeroInclusion.measurable
    P.continuous_nilradicalCompactMul.measurable P.splitSliceEquiv.continuous.measurable
    (fun m y => Subtype.ext ((P.commute_splitPartExp (m : P.leviSubgroup)
      y.val.toAdd).map P.leviSubgroup.subtype).eq)
    hν μL μA (μN.prod κ) rfl (c₀ : ℝ≥0∞)⁻¹ hmap
  let Z := twistedCentralizer (MonoidHom.id R.zeroGroup) γ
  have hZ : IsClosed (Z : Set R.zeroGroup) := by
    unfold Z
    rw [twistedCentralizer_id]
    exact Set.isClosed_centralizer _
  have : measures.centralizer.IsHaarMeasure := measures.haar
  have : IsMulRightInvariant measures.centralizer := measures.rightInvariant
  obtain ⟨d, hd, hd', hproj⟩ := map_projection_of_compact H Z hle hH hZ measures.compatible hν
  have hc := ENNReal.coe_ne_zero.mpr hc₀.ne'
  refine ⟨d⁻¹ * (c₀ : ℝ≥0∞), mul_ne_zero (ENNReal.inv_ne_zero.mpr hd') hc,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) ENNReal.coe_ne_top, ?_⟩
  let ψ := fun p : L.zeroGroup × (P.nilradicalSubgroup × R.maximalCompact) =>
    leftQuotientMap H (P.leviZeroInclusion p.1 * P.nilradicalCompactMul p.2)
  have hm : Measurable ψ := (leftQuotient_isOpenQuotientMap H).continuous.measurable.comp
    ((P.continuous_leviZeroInclusion.comp continuous_fst).mul
      (P.continuous_nilradicalCompactMul.comp continuous_snd)).measurable
  change measures.quotient = _ • (μL.prod (μN.prod κ)).map (leftQuotientProjection hle ∘ ψ)
  change (μL.prod (μN.prod κ)).map ψ = _ at key
  rw [← Measure.map_map (continuous_leftQuotientProjection hle).measurable hm, key,
    Measure.map_smul, hproj, mul_smul, smul_smul (c₀ : ℝ≥0∞), ENNReal.mul_inv_cancel hc
      ENNReal.coe_ne_top, one_smul, smul_smul, ENNReal.inv_mul_cancel hd hd', one_smul]
  exact (continuous_leftQuotientProjection hle).measurable.aemeasurable

end ParabolicPair

/-- The orbital measure on the actual centralizer quotient in parabolic coordinates. -/
theorem regularCartanOrbitalMeasure (R : RealReductiveGroup A G) :
    RegularCartanOrbitalMeasureStatement R := by
  intro P
  refine ⟨P.splitPartSlice_mem_splitZeroPart, ?_⟩
  intro hI 𝔥 hh hs γ hγ hr μ hμ measures μL hμL _ _ μN hμN
  let Z := twistedCentralizer (MonoidHom.id R.zeroGroup) γ
  have he : Z = Subgroup.centralizer {γ} := twistedCentralizer_id γ
  have := R.t2Space
  have hz : IsClosed (Z : Set R.zeroGroup) := by rw [he]; exact Set.isClosed_centralizer _
  have ha := P.splitSliceHom_range_le_centralizer (γ := γ)
    (P.mem_leviSlice_of_mem_cartanSubgroup hs ⟨γ, hγ⟩)
  have hn := R.centralizer_le_normalizer_fixed_of_innerType hI hr
  rw [R.fixedSubalgebra_eq_of_isRegular_of_adjoint_fixes hr hh.1
    (R.mem_cartanSubgroup.mp hγ), ← he] at hn
  have := P.compact_split_centralizer_quotient hI hh hs hz ha hn
  exact P.orbitalMeasure_of_compact_quotient hI ha μ measures μL μN

end Langlands.RealReductive
