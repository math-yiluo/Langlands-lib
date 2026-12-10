import Langlands.Automorphic.OperatorDeterminantSliceMeasure
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Global.AdelicFiniteVolumeProof

/-! # The norm-one rational quotient measure of a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped Classical CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The preimage of the norm-one adelic group in the cover. -/
def coverNormOneSubgroup (π : E →* AdelicGroupPoints F G) : Subgroup E :=
  (normOneSubgroup F G).comap π

local notation "H" => coverNormOneSubgroup π
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G

variable (π) in
/-- The projection restricted to the norm-one subgroups. -/
def coverNormOneProjection : H →* A₁ :=
  π.subgroupComap A₁

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
theorem isCoveringMap_coverNormOneProjection (hπ : IsFiniteCentralCovering π) :
    IsCoveringMap (coverNormOneProjection π) :=
  hπ.isCoveringMap.restrictPreimage (A₁ : Set (AdelicGroupPoints F G))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
theorem surjective_coverNormOneProjection (hπ : IsFiniteCentralCovering π) :
    Function.Surjective (coverNormOneProjection π) := by
  intro y
  obtain ⟨x, hx⟩ := hπ.surjective y.val
  have hx₀ : x ∈ H := by change π x ∈ A₁; rw [hx]; exact y.property
  exact ⟨⟨x, hx₀⟩, Subtype.ext hx⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem isProperMap_coverNormOneProjection (hπ : IsFiniteCentralCovering π) :
    IsProperMap (coverNormOneProjection π) := by
  have h := isCoveringMap_coverNormOneProjection hπ
  refine isProperMap_groupHom_of_finiteKernel h.continuous h.isOpenMap
    (surjective_coverNormOneProjection hπ) ?_
  refine (hπ.finite_ker.preimage Subtype.val_injective.injOn).subset ?_
  intro x hx
  exact congrArg Subtype.val (show coverNormOneProjection π x = 1 from hx)

/-- The rational splitting restricted to the norm-one subgroup. -/
def coverNormOneRationalLift (hσ : IsRationalLift π σ) : Γ →* H where
  toFun x := ⟨σ (rationalNormOneSubgroupInclusion F G x), by
    change π (σ (rationalNormOneSubgroupInclusion F G x)) ∈ A₁
    rw [hσ]
    exact x.val.property⟩
  map_one' := by
    apply Subtype.ext
    change σ (rationalNormOneSubgroupInclusion F G 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    change σ (rationalNormOneSubgroupInclusion F G (x * y)) =
      σ (rationalNormOneSubgroupInclusion F G x) * σ (rationalNormOneSubgroupInclusion F G y)
    rw [map_mul, map_mul]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [TopologicalSpace E] [IsTopologicalGroup E] in
theorem coverNormOneProjection_rationalLift (hσ : IsRationalLift π σ) (x : Γ) :
    coverNormOneProjection π (coverNormOneRationalLift hσ x) = x.val :=
  Subtype.ext (hσ (rationalNormOneSubgroupInclusion F G x))

local notation "Γ̃[" hσ "]" => MonoidHom.range (coverNormOneRationalLift hσ)

/-- The left quotient of the norm-one group by the rational lift. -/
abbrev CoverNormOneRationalQuotient (hσ : IsRationalLift π σ) :=
  LeftCosetSpace Γ̃[hσ]

local notation "Q̃[" hσ "]" => CoverNormOneRationalQuotient hσ

omit [IsTopologicalGroup E] in
theorem isDiscrete_coverNormOneRationalLift (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) : IsDiscrete (Γ̃[hσ] : Set H) := by
  let project : Γ̃[hσ] → Γ := fun x => ⟨coverNormOneProjection π x.val, by
    obtain ⟨q, hq⟩ := x.property
    rw [← hq, coverNormOneProjection_rationalLift]
    exact q.property⟩
  have hc : Continuous project :=
    ((isCoveringMap_coverNormOneProjection hπ).continuous.comp continuous_subtype_val).subtype_mk _
  apply SetLike.isDiscrete_iff_discreteTopology.mpr
  apply DiscreteTopology.of_continuous_injective hc
  rintro ⟨_, q, rfl⟩ ⟨_, r, rfl⟩ hqr
  have he := congrArg Subtype.val hqr
  change coverNormOneProjection π (coverNormOneRationalLift hσ q) =
    coverNormOneProjection π (coverNormOneRationalLift hσ r) at he
  rw [coverNormOneProjection_rationalLift, coverNormOneProjection_rationalLift] at he
  exact Subtype.ext (congrArg (coverNormOneRationalLift hσ) (Subtype.ext he))

omit [IsTopologicalGroup E] in
theorem locallyCompactSpace_coverNormOneSubgroup (hπ : IsFiniteCentralCovering π) :
    LocallyCompactSpace H := by
  let := hπ.locallyCompactSpace
  exact ((isClosed_normOneSubgroup F G).preimage hπ.isCoveringMap.continuous).locallyCompactSpace

theorem borelSpace_coverNormOneRationalQuotient (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) : BorelSpace Q̃[hσ] := by
  let := hπ.t2Space
  let := hπ.secondCountableTopology
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set E)
  let := locallyCompactSpace_coverNormOneSubgroup hπ
  let : PolishSpace H := locallyCompactGroup_polishSpace H
  exact discreteQuotientBorelSpace Γ̃[hσ] (isDiscrete_coverNormOneRationalLift hπ hσ)

/-- Left Haar measure on the norm-one subgroup of the cover. -/
def coverNormOneHaarMeasure (hπ : IsFiniteCentralCovering π) : Measure H :=
  letI : LocallyCompactSpace H := locallyCompactSpace_coverNormOneSubgroup hπ
  Measure.haar

theorem isHaarMeasure_coverNormOneHaarMeasure (hπ : IsFiniteCentralCovering π) :
    (coverNormOneHaarMeasure hπ).IsHaarMeasure := by
  let := locallyCompactSpace_coverNormOneSubgroup hπ
  exact inferInstanceAs (Measure.haar : Measure H).IsHaarMeasure

/-- The quotient Haar measure by the lifted rational points in the norm-one cover. -/
def coverNormOneQuotientMeasure (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) : Measure Q̃[hσ] :=
  letI : SecondCountableTopology E := hπ.secondCountableTopology
  letI : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set E)
  discreteQuotientMeasure Γ̃[hσ] (isDiscrete_coverNormOneRationalLift hπ hσ)
    (coverNormOneHaarMeasure hπ)

/-- The projection of the two norm-one rational quotients. -/
def coverNormOneQuotientProjection (hσ : IsRationalLift π σ) :
    Q̃[hσ] → NormOneRationalQuotient F G :=
  splitCoverProjection (coverNormOneProjection_rationalLift hσ)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
theorem continuous_coverNormOneQuotientProjection (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) : Continuous (coverNormOneQuotientProjection hσ) :=
  continuous_splitCoverProjection _ (isCoveringMap_coverNormOneProjection hπ).continuous

/-- The covering norm-one quotient pushes forward to a positive multiple of
the linear quotient Haar measure and gives positive measure to nonempty open sets. -/
def CoverNormOneQuotientMeasureStatement : Prop :=
  ∀ (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ),
    (∃ c : ℝ≥0, 0 < c ∧
      Measure.map (coverNormOneQuotientProjection hσ) (coverNormOneQuotientMeasure hπ hσ) =
        (c : ℝ≥0∞) • normOneRationalQuotientHaarMeasure F G) ∧
      (coverNormOneQuotientMeasure hπ hσ).IsOpenPosMeasure ∧
      (IsConnectedReductive G → IsFiniteMeasure (coverNormOneQuotientMeasure hπ hσ))

theorem coverNormOneQuotientMeasure_spec :
    CoverNormOneQuotientMeasureStatement (π := π) (σ := σ) := by
  intro hπ hσ
  let := hπ.t2Space
  let := hπ.secondCountableTopology
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set E)
  let := borelSpace_coverNormOneRationalQuotient hπ hσ
  let p := coverNormOneProjection π
  let m := coverNormOneHaarMeasure hπ
  let baseHaar : Measure A₁ := Measure.haar
  let dΓ := isDiscrete_rationalNormOneSubgroup F G
  let D := fundamentalDomain Γ dΓ
  have hd := measurableSet_fundamentalDomain Γ dΓ
  let := isHaarMeasure_coverNormOneHaarMeasure hπ
  have hpc : Continuous p := (isCoveringMap_coverNormOneProjection hπ).continuous
  let : (Measure.map p m).IsHaarMeasure := Measure.isHaarMeasure_map m p hpc
    (surjective_coverNormOneProjection hπ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_coverNormOneProjection hπ)).2
  let c := Measure.haarScalarFactor (Measure.map p m) baseHaar
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hp := Measure.isMulLeftInvariant_eq_smul (Measure.map p m) baseHaar
  have hFund : IsFundamentalDomain Γ̃[hσ] (p ⁻¹' D) m :=
    IsFundamentalDomain.mk' (hd.preimage hpc.measurable).nullMeasurableSet
      (existsUnique_mul_mem_preimage (coverNormOneProjection_rationalLift hσ)
        (fundamentalDomain_unique Γ dΓ))
  have hm : coverNormOneQuotientMeasure hπ hσ =
      Measure.map (LeftCosetSpace.mk Γ̃[hσ]) (m.restrict (p ⁻¹' D)) :=
    discreteQuotientMeasure_eq Γ̃[hσ] (isDiscrete_coverNormOneRationalLift hπ hσ) m hFund
  have hproj := (continuous_coverNormOneQuotientProjection hπ hσ).measurable
  have heq : Measure.map (coverNormOneQuotientProjection hσ) (coverNormOneQuotientMeasure hπ hσ) =
      (c : ℝ≥0∞) • normOneRationalQuotientHaarMeasure F G := by
    rw [hm, Measure.map_map hproj (measurable_mk _)]
    change Measure.map (LeftCosetSpace.mk Γ ∘ p) (m.restrict (p ⁻¹' D)) = _
    rw [← Measure.map_map (measurable_mk _) hpc.measurable,
      (MeasurePreserving.restrict_preimage ⟨hpc.measurable, hp⟩ hd).map_eq,
      Measure.restrict_smul, Measure.map_smul _ (measurable_mk _).aemeasurable]
    rfl
  refine ⟨⟨c, hc, heq⟩, ?_, fun hG => ?_⟩
  · exact isOpenPosMeasure_discreteQuotientMeasure Γ̃[hσ]
      (isDiscrete_coverNormOneRationalLift hπ hσ) m
  · let := AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
    refine ⟨?_⟩
    have h := congrArg (fun ν : Measure (NormOneRationalQuotient F G) => ν univ) heq
    rw [Measure.map_apply hproj MeasurableSet.univ, preimage_univ, Measure.smul_apply] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

end Langlands.Covering.CentralCover
