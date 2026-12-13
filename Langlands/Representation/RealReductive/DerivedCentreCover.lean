import Langlands.Global.SplitCoverLeftCosetProjection
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Langlands.Representation.RealReductive.DerivedReductive
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.InductionRepresentation
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Covering.Quotient

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [ConnectedSpace G]

include R in
/-- The central product is a finite central covering for the subgroup topologies. -/
theorem finiteCentralCover_derivedCentreMultiplication :
    IsFiniteCentralCover (derivedCentreMultiplication G) := by
  have := R.t2Space
  have := R.locallyCompactSpace
  have := R.secondCountableTopology
  have := R.derivedReductive.locallyCompactSpace
  have := R.centralReductive.locallyCompactSpace
  have := R.derivedReductive.secondCountableTopology
  have := R.centralReductive.secondCountableTopology
  have : SigmaCompactSpace (commutator G) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace (centreIdentityComponent G) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hc : Continuous (derivedCentreMultiplication G) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hs := R.surjective_derivedCentreMultiplication
  have hf := R.finite_ker_derivedCentreMultiplication
  have ho := (derivedCentreMultiplication G).isOpenMap_of_sigmaCompact hs hc
  have hq := (ho.isQuotientMap hc hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    hf.isDiscrete
  exact ⟨hs, hq.isCoveringMap.isLocalHomeomorph, hf, ker_derivedCentreMultiplication_le_center⟩

variable (hc : IsCompact (Subgroup.center G : Set G))

include hc in
theorem zeroGroup_eq_top_of_compact_center : R.zeroGroup = ⊤ := by
  refine eq_top_iff.mpr fun g _ => R.mem_zeroGroup_iff_abs.mpr fun χ hχ => ?_
  obtain ⟨⟨d,t⟩, rfl⟩ := R.surjective_derivedCentreMultiplication g
  have hd : χ (d : G) = 1 := Abelianization.commutator_subset_ker χ d.2
  rw [derivedCentreMultiplication_apply, map_mul, hd, one_mul]
  apply (characterLog_eq_zero_iff χ _).mp
  have ht := centreIdentityComponent_le_center t.2
  obtain ⟨k, hk, hmax⟩ := hc.exists_isMaxOn ⟨1, (Subgroup.center G).one_mem⟩
    (continuous_characterLog χ hχ).continuousOn
  have hkk : characterLog χ (k * k) ≤ characterLog χ k := hmax ((Subgroup.center G).mul_mem hk hk)
  have hz : characterLog χ (t : G) ≤ characterLog χ k := hmax ht
  have hi : characterLog χ (t : G)⁻¹ ≤ characterLog χ k := hmax ((Subgroup.center G).inv_mem ht)
  rw [characterLog_mul] at hkk
  rw [characterLog_inv] at hi
  linarith

include hc in
theorem lieSplitComponent_eq_bot_of_compact_center : R.lieSplitComponent = ⊥ := by
  refine eq_bot_iff.mpr fun X hX => ?_
  exact R.eq_zero_of_mem_lieSplitComponent_of_exp_mem R.isInnerType_of_connectedSpace hX
    (by rw [R.zeroGroup_eq_top_of_compact_center hc]; trivial)

include hc in
theorem center_le_maximalCompact_of_compact_center : Subgroup.center G ≤ R.maximalCompact := by
  intro z hz
  exact R.mem_maximalCompact_of_mem_center R.isInnerType_of_connectedSpace hz
    (by rw [R.zeroGroup_eq_top_of_compact_center hc]; trivial)

theorem derivedReductive_mem_maximalCompact (d : commutator G) :
    d ∈ R.derivedReductive.maximalCompact ↔ (d : G) ∈ R.maximalCompact := by
  rw [R.derivedReductive.mem_maximalCompact_iff_dagger_mul_self,
    R.mem_maximalCompact_iff_dagger_mul_self]
  rfl

include hc in
theorem maximalCompact_image_derivedCentreMultiplication :
    (derivedCentreMultiplication G) ''
      ((R.derivedReductive.maximalCompact : Set (commutator G)) ×ˢ Set.univ) =
        (R.maximalCompact : Set G) := by
  have ht (t : centreIdentityComponent G) : (t : G) ∈ R.maximalCompact :=
    R.center_le_maximalCompact_of_compact_center hc (centreIdentityComponent_le_center t.2)
  ext g
  constructor
  · rintro ⟨⟨d,t⟩, ⟨hd,_⟩, rfl⟩
    exact R.maximalCompact.mul_mem ((R.derivedReductive_mem_maximalCompact d).mp hd) (ht t)
  · intro hg
    obtain ⟨⟨d,t⟩, rfl⟩ := R.surjective_derivedCentreMultiplication g
    exact ⟨(d,t), ⟨(R.derivedReductive_mem_maximalCompact d).mpr
      ((R.maximalCompact.mul_mem_cancel_right (ht t)).mp hg), trivial⟩, rfl⟩

theorem derivedReductive_zeroGroup : R.derivedReductive.zeroGroup = ⊤ := by
  have := connectedSpace_commutator (G := G)
  have := R.finite_center_commutator
  exact R.derivedReductive.zeroGroup_eq_top_of_compact_center
    (Set.finite_coe_iff.mp this).isCompact

theorem derivedReductive_lieSplitComponent : R.derivedReductive.lieSplitComponent = ⊥ := by
  have := connectedSpace_commutator (G := G)
  have := R.finite_center_commutator
  exact R.derivedReductive.lieSplitComponent_eq_bot_of_compact_center
    (Set.finite_coe_iff.mp this).isCompact

/-- Central multiplication on the two full norm-one subgroups. -/
def derivedCentreSliceHom (h : IsCompact (Subgroup.center G : Set G)) :
    R.derivedReductive.zeroGroup × centreIdentityComponent G →* R.zeroGroup where
  toFun x := ⟨derivedCentreMultiplication G (x.1, x.2),
    (R.zeroGroup_eq_top_of_compact_center h).symm ▸ Subgroup.mem_top _⟩
  map_one' := Subtype.ext (map_one (derivedCentreMultiplication G))
  map_mul' x y := Subtype.ext (map_mul (derivedCentreMultiplication G)
    ((x.1 : commutator G), x.2) ((y.1 : commutator G), y.2))

open MeasureTheory

local notation "D₀" => R.derivedReductive.zeroGroup
local notation "T" => centreIdentityComponent G

theorem surjective_derivedCentreSliceHom : Function.Surjective (R.derivedCentreSliceHom hc) := by
  intro x
  obtain ⟨⟨d,t⟩, h⟩ := R.surjective_derivedCentreMultiplication x.1
  exact ⟨(⟨d, by rw [R.derivedReductive_zeroGroup]; trivial⟩,t), Subtype.ext h⟩

theorem isProperMap_derivedCentreSliceHom : IsProperMap (R.derivedCentreSliceHom hc) := by
  have := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.derivedReductive.locallyCompactSpace_zeroGroup
  have := R.derivedReductive.secondCountableTopology_zeroGroup
  have := R.centralReductive.secondCountableTopology
  have := compactSpace_centreIdentityComponent hc
  have : SigmaCompactSpace D₀ := sigmaCompactSpace_of_locallyCompact_secondCountable
  let q := R.derivedCentreSliceHom hc
  let j : D₀ × T → commutator G × T := fun x => (x.1, x.2)
  have hj : Function.Injective j := by
    intro x y he
    have h := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) h
  have hq : Continuous q :=
    (R.finiteCentralCover_derivedCentreMultiplication.isLocalHomeomorph.continuous.comp
      (show Continuous j from (continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _
  have hs := R.surjective_derivedCentreSliceHom hc
  apply Langlands.Global.isProperMap_groupHom_of_finiteKernel hq
    (q.isOpenMap_of_sigmaCompact hs hq) hs
  refine (R.finite_ker_derivedCentreMultiplication.preimage hj.injOn).subset ?_
  intro x hx
  have he : q x = 1 := hx
  exact congrArg (fun y : R.zeroGroup => (y : G)) he

/-- Normalizing the derived Haar measure for a given Haar measure on the target. -/
theorem haar_product_derivedCentreSliceHom [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    [MeasurableSpace D₀] [BorelSpace D₀] [MeasurableSpace T] [BorelSpace T]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ (ν : Measure D₀) (τ : Measure T), ν.IsHaarMeasure ∧ τ.IsHaarMeasure ∧
      IsProbabilityMeasure τ ∧ (ν.prod τ).map (R.derivedCentreSliceHom hc) = μ := by
  have := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have := R.derivedReductive.locallyCompactSpace_zeroGroup
  have := R.derivedReductive.secondCountableTopology_zeroGroup
  have := R.centralReductive.secondCountableTopology
  have := compactSpace_centreIdentityComponent hc
  let ν : Measure D₀ := MeasureTheory.Measure.haar
  let τ : Measure T := Measure.haarMeasure ⊤
  have ht : IsProbabilityMeasure τ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let q := R.derivedCentreSliceHom hc
  have hp := R.isProperMap_derivedCentreSliceHom hc
  have hs := R.surjective_derivedCentreSliceHom hc
  let m := (ν.prod τ).map q
  have hm : m.IsHaarMeasure := Measure.isHaarMeasure_map _ q hp.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  let c := Measure.haarScalarFactor μ m
  have hpos : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μ m).ne'
  refine ⟨c • ν, τ, Measure.IsHaarMeasure.nnreal_smul ν hpos, inferInstance, ht, ?_⟩
  rw [Measure.prod_smul_left, Measure.map_smul]
  · exact (Measure.isMulLeftInvariant_eq_smul μ m).symm
  · exact hp.continuous.measurable.aemeasurable

end Langlands.RealReductive.RealReductiveGroup
