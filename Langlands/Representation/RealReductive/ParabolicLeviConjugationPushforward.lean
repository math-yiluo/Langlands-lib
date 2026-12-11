import Langlands.Geometry.Manifold.LinearLieGroup.SubgroupConjugationPushforward
import Langlands.Representation.RealReductive.ParabolicInducingSliceHaar
import Langlands.Representation.RealReductive.ParabolicLeviConjugationFibres
import Langlands.Representation.RealReductive.ParabolicLeviSliceHaar

/-! # Local pushforward of the Levi slice conjugation measure -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Topology
open scoped NNReal ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "eG" => R.zeroGroupUnitsEquiv
local notation "eL" => P.leviSliceRangeEquiv
local notation "H" => P.leviSliceRange
local notation "Q" => ConjugationQuotient P.leviSliceRange

local instance : MeasurableSpace R.zeroGroupToUnits.range := borel _
local instance : BorelSpace R.zeroGroupToUnits.range := ⟨rfl⟩
local instance : MeasurableSpace H := borel _
local instance : BorelSpace H := ⟨rfl⟩
local instance : SecondCountableTopology R.zeroGroupToUnits.range := secondCountableTopology_subgroup _
local instance : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroupToUnits.range)

/-- The nilradical and compact product in the linear realization of the zero group. -/
def leviConjugationParameter (p : P.nilradicalSubgroup × R.maximalCompact) :
    R.zeroGroupToUnits.range :=
  eG (⟨p.1, P.nilradicalSubgroup_le_zeroGroup p.1.property⟩ *
    (R.maximalCompactZeroGroupEquiv p.2 : R.zeroGroup))

@[fun_prop] theorem continuous_leviConjugationParameter : Continuous P.leviConjugationParameter :=
  (eG).continuous.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).mul
    (continuous_subtype_val.comp (R.maximalCompactZeroGroupEquiv.continuous.comp continuous_snd)))

/-- A Levi, nilradical and compact triple gives a representative in the conjugation quotient. -/
def leviConjugationRepresentative (p : (P.leviSlice × P.nilradicalSubgroup) × R.maximalCompact) :
    Q :=
  ConjugationQuotient.mk H (P.leviConjugationParameter (p.1.2, p.2)) (eL p.1.1)

@[fun_prop] theorem continuous_leviConjugationRepresentative :
    Continuous P.leviConjugationRepresentative :=
  (ConjugationQuotient.isOpenQuotientMap_mk H).continuous.comp
    ((P.continuous_leviConjugationParameter.comp (continuous_fst.snd.prodMk continuous_snd)).prodMk
      ((eL).continuous.comp continuous_fst.fst))

/-- The absolute transverse conjugation determinant on the quotient. -/
def leviConjugationDensity : Q → ℝ≥0∞ :=
  R.isExpLieAlgebra_zeroGroupUnits.subgroupOrbitDensity P.isExpLieSubgroup_leviSliceRange

theorem measurable_leviConjugationDensity : Measurable P.leviConjugationDensity :=
  R.isExpLieAlgebra_zeroGroupUnits.measurable_subgroupOrbitDensity
    P.isExpLieSubgroup_leviSliceRange

theorem leviConjugationDensity_mk (hI : R.IsInnerType) (x : R.zeroGroup) (z : P.leviSlice) :
    let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
    P.leviConjugationDensity (ConjugationQuotient.mk H (eG x) (eL z)) =
      ENNReal.ofReal ((P.nilradicalLangJacobian l * Real.exp (P.rho (P.splitCoord l))) ^ 2) := by
  rw [leviConjugationDensity, IsExpLieAlgebra.subgroupOrbitDensity_mk]
  simpa only [(eL).symm_apply_apply] using
    congrArg ENNReal.ofReal (P.abs_weylDenominator_leviSliceRange hI (eL z))

variable [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

/-- The quotient measure induced by Levi, nilradical and compact Haar coordinates. -/
def leviConjugationMeasure (c : ℝ≥0) (μL : Measure P.leviSlice)
    (μN : Measure P.nilradicalSubgroup) : Measure Q :=
  ConjugationQuotient.factorizationMeasure H (μL.map eL) (c • (μN.prod R.maximalCompactHaar))
    P.leviConjugationParameter

omit [BorelSpace P.nilradicalSubgroup] in
private theorem measurePreserving_leviNilradicalCompact (μL : Measure P.leviSlice)
    (μN : Measure P.nilradicalSubgroup) [SFinite μN] :
    MeasurePreserving
      (fun p : (P.leviSlice × P.nilradicalSubgroup) × R.maximalCompact =>
        (eL p.1.1, p.1.2, p.2))
      ((μL.prod μN).prod R.maximalCompactHaar) ((μL.map eL).prod (μN.prod R.maximalCompactHaar)) := by
  let dk := R.maximalCompactHaar
  have heL : Measurable (eL : P.leviSlice → H) := (eL).continuous.measurable
  have he : MeasurePreserving (Prod.map eL id)
      (μL.prod (μN.prod dk)) ((μL.map eL).prod (μN.prod dk)) := by
    refine ⟨heL.prodMap measurable_id, ?_⟩
    simpa only [Measure.map_id] using (Measure.map_prod_map μL (μN.prod dk) heL measurable_id).symm
  exact he.comp (measurePreserving_prodAssoc μL μN dk)

theorem leviConjugationMeasure_eq_smul_map (c : ℝ≥0) (μL : Measure P.leviSlice)
    (μN : Measure P.nilradicalSubgroup) [SFinite μL] [SFinite μN] :
    P.leviConjugationMeasure c μL μN =
      c • (((μL.prod μN).prod R.maximalCompactHaar).map P.leviConjugationRepresentative) := by
  let dk := R.maximalCompactHaar
  let β := P.leviConjugationParameter
  have hm := ConjugationQuotient.measurable_mk_factorization H β
    P.continuous_leviConjugationParameter.measurable
  have hs : MeasurePreserving Prod.swap ((μL.map eL).prod (μN.prod dk))
      ((μN.prod dk).prod (μL.map eL)) := Measure.measurePreserving_swap
  have hr := hs.comp (P.measurePreserving_leviNilradicalCompact μL μN)
  rw [leviConjugationMeasure, ConjugationQuotient.factorizationMeasure,
    Measure.prod_smul_left, Measure.map_smul c hm.aemeasurable, ← hr.map_eq,
    Measure.map_map hm hr.measurable]
  rfl

private theorem map_inducingSliceCompactMul [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup)
    (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)
    [SFinite μN]
    (c : ℝ≥0) (hμ : μ = c • ((μL.prod μN).prod R.maximalCompactHaar).map P.inducingSliceCompactMul) :
    μ.map eG = ((μL.map eL).prod (c • (μN.prod R.maximalCompactHaar))).map
      (fun p : H × (P.nilradicalSubgroup × R.maximalCompact) =>
        (p.1 : R.zeroGroupToUnits.range) * P.leviConjugationParameter p.2) := by
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let m := fun p : H × (P.nilradicalSubgroup × R.maximalCompact) =>
    (p.1 : R.zeroGroupToUnits.range) * P.leviConjugationParameter p.2
  have hm : Measurable m :=
    (continuous_subtype_val.comp continuous_fst).measurable.mul
      (P.continuous_leviConjugationParameter.measurable.comp measurable_snd)
  have heG : Measurable (eG : R.zeroGroup → R.zeroGroupToUnits.range) := (eG).continuous.measurable
  have hr := P.measurePreserving_leviNilradicalCompact μL μN
  change μ.map eG = ((μL.map eL).prod (c • (μN.prod R.maximalCompactHaar))).map m
  rw [hμ, Measure.map_smul c heG.aemeasurable,
    Measure.map_map heG P.continuous_inducingSliceCompactMul.measurable,
    Measure.prod_smul_right, Measure.map_smul c hm.aemeasurable, ← hr.map_eq,
    Measure.map_map hm hr.measurable]
  congr 2
  funext p
  change eG (P.inducingSliceCompactMul p) =
    (eL p.1.1 : R.zeroGroupToUnits.range) * P.leviConjugationParameter (p.1.2, p.2)
  rw [show (eL p.1.1 : R.zeroGroupToUnits.range) = eG (p.1.1 : R.zeroGroup) from rfl,
    leviConjugationParameter, ← map_mul]
  exact congrArg eG (Subtype.ext (mul_assoc _ _ _))

set_option maxHeartbeats 600000 in
/-- Over an ambient regular point, the quotient conjugation map locally transports
the determinant-weighted quotient measure to Haar measure. -/
theorem exists_leviConjugation_pushforward (hR : R.IsConnectedRealPoints)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)
    [IsHaarMeasure μ] [IsHaarMeasure μL] [SFinite μN]
    (c : ℝ≥0) (hμ : μ = c • ((μL.prod μN).prod R.maximalCompactHaar).map P.inducingSliceCompactMul)
    (q : Q) (hq : R.IsRegular (P.leviConjugation q : G)) :
    ∃ S : Set Q, q ∈ S ∧ IsOpen S ∧ IsOpenEmbedding (fun z : S => P.leviConjugation z) ∧
      (((P.leviConjugationMeasure c μL μN).withDensity P.leviConjugationDensity).restrict S).map
        P.leviConjugation = μ.restrict (P.leviConjugation '' S) := by
  let hI := connectedRealPointsInnerType A G R hR
  let h := R.isExpLieAlgebra_zeroGroupUnits
  let W := P.leviSliceRangeLie
  let b := Module.finBasis ℝ R.zeroGroupLieAlgebra
  let : LocallyCompactSpace R.zeroGroupToUnits.range := h.locallyCompactSpace
  let : LocallyCompactSpace H := P.isClosed_leviSliceRange.locallyCompactSpace
  let : (μ.map eG).IsHaarMeasure := (eG).isHaarMeasure_map μ
  let : (μL.map eL).IsHaarMeasure := (eL).isHaarMeasure_map μL
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hI μ
  let : (μ.map eG).IsMulRightInvariant := QuotientIntegration.isMulRightInvariant_map eG μ
  let : (μL.map eL).IsMulRightInvariant := P.isMulRightInvariant_leviSliceRange hI (μL.map eL)
  obtain ⟨V, hV⟩ := W.exists_isCompl
  let p := W.projection V hV
  have hpW (z : R.zeroGroupLieAlgebra) : p z ∈ W := W.projection_apply_mem hV z
  have hWp (z : R.zeroGroupLieAlgebra) (hz : z ∈ W) : p z = z :=
    W.projection_apply_left hV (⟨z, hz⟩ : W)
  obtain ⟨⟨x, u⟩, rfl⟩ := Quotient.exists_rep q
  change R.IsRegular (P.leviConjugation (ConjugationQuotient.mk H x u) : G) at hq
  have hu : R.IsRegular (((eL).symm u : R.zeroGroup) : G) := by
    rw [← (eG).apply_symm_apply x, ← (eL).apply_symm_apply u, P.leviConjugation_mk] at hq
    let a : G := (((eG).symm x)⁻¹ : R.zeroGroup)
    let l : G := ((eL).symm u : R.zeroGroup)
    exact (R.isRegular_conjugate_iff a l).mp (by
      simpa only [a, l, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using hq)
  obtain ⟨S, hx, hS, he, hm⟩ := h.exists_subgroupOrbit_pushforward b hpW
    P.isExpLieSubgroup_leviSliceRange (μ.map eG) (μL.map eL) (c • (μN.prod R.maximalCompactHaar))
    P.leviConjugationParameter P.continuous_leviConjugationParameter.measurable
    (P.map_inducingSliceCompactMul μ μL μN c hμ) hWp x u
    (P.weylDenominator_ne_zero_leviSliceRange hR u hu)
  refine ⟨S, hx, hS, (eG).symm.toHomeomorph.isOpenEmbedding.comp he, ?_⟩
  let Φ := ConjugationQuotient.conjugate H
  let e := (eG).toHomeomorph.toMeasurableEquiv
  have himage : e.symm ⁻¹' (P.leviConjugation '' S) = Φ '' S := by
    rw [← e.image_eq_preimage_symm, Set.image_image]
    exact congrArg (fun f : Q → R.zeroGroupToUnits.range => f '' S)
      (funext fun q => (eG).apply_symm_apply (Φ q))
  change ((((P.leviConjugationMeasure c μL μN).withDensity P.leviConjugationDensity).restrict S).map
    (e.symm ∘ Φ)) = _
  rw [← Measure.map_map e.symm.measurable (ConjugationQuotient.continuous_conjugate H).measurable]
  change (((P.leviConjugationMeasure c μL μN).withDensity P.leviConjugationDensity).restrict S).map
    Φ = (μ.map e).restrict (Φ '' S) at hm
  rw [hm, ← himage, ← e.symm.restrict_map, e.map_symm_map]

end Langlands.RealReductive.ParabolicPair
