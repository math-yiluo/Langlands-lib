import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalNestedFourierCoverageAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalNestedLeviOrbits
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalNestedLeviRadicalNormalization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierAnalyticAtProof

/-! # The normalized cover of the nested Fourier comparison -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandardParabolicLift

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (p : SemistandardSpectralIndex i) (m : LeviModel p)

local instance coverageProofLeviAffine : IsAffineHom m.scheme.X.hom := m.reductive.isAffineHom
local instance coverageProofLeviFiniteType : LocallyOfFiniteType m.scheme.X.hom := by
  let := m.reductive.smooth
  infer_instance

set_option hygiene false in
local notation "iM" => semistandardLeviSplitTorus p m.represents

variable {ν νM : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {KM : OpenSubgroup (rationalPoints m.scheme)}
  (hKM : IsCompact (KM : Set (rationalPoints m.scheme)))
  (hPMK : IsIwasawaPair (standardParabolicPoints iM νM ∅) KM.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))

section Haar

variable {q : SemistandardSpectralIndex iM} {r : SemistandardSpectralIndex i}

/-- The composite final-Levi point map carries the Haar measure of mass one on
the trace of `KM` to the Haar measure of mass one on the trace of `K`, when
`KM` is the trace of `K` on the outer Levi. -/
private theorem finalLeviHaar_measurePreserving
    (lift : RationalSemistandardParabolicLift p m q r)
    (htrace : ∀ x : rationalPoints m.scheme, x ∈ KM ↔ rationalPoints.map m.inclusion x ∈ K) :
    MeasurePreserving (lift.leviEquiv lift.innerLeviPointsEquiv)
      (subgroupCompactOpenHaar KM hKM (levi q) (isClosed_levi_of_model (chosenLeviModel q)))
      (subgroupCompactOpenHaar K hK (levi r) (isClosed_levi_of_model (chosenLeviModel r))) := by
  let e := lift.leviEquiv lift.innerLeviPointsEquiv
  let measureM := subgroupCompactOpenHaar KM hKM (levi q) (isClosed_levi_of_model (chosenLeviModel q))
  let : LocallyCompactSpace (levi q) := (isClosed_levi_of_model (chosenLeviModel q)).locallyCompactSpace
  have : (Measure.map e measureM).IsHaarMeasure := e.isHaarMeasure_map measureM
  have : (Measure.map e measureM).Regular := Measure.Regular.map e.toHomeomorph
  have hmeas : Measurable (⇑e) := e.continuous.measurable
  refine ⟨hmeas, ?_⟩
  apply compactOpenHaarAlong_eq_of_mass_one
  change measureM.map e {x : levi r | (x : rationalPoints G) ∈ K} = 1
  have hset : MeasurableSet {x : levi r | (x : rationalPoints G) ∈ K} :=
    (K.isOpen.preimage continuous_subtype_val).measurableSet
  rw [Measure.map_apply hmeas hset]
  have he : e ⁻¹' {x : levi r | (x : rationalPoints G) ∈ K} =
      {x : levi q | (x : rationalPoints m.scheme) ∈ KM} := by
    ext x
    change ((lift.innerLeviPointsEquiv x : levi p) : rationalPoints G) ∈ K ↔
      (x : rationalPoints m.scheme) ∈ KM
    rw [lift.innerLeviPointsEquiv_coe]
    exact (htrace x).symm
  rw [he]
  exact subgroupCompactOpenHaar_mass _ _ _ _

end Haar

variable
  {Z : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ r, (Z r).toGrp ⟶ (chosenLeviModel r).scheme) (ha : ∀ r, IsSplitComponent (a r))
  [∀ r, ((chosenLeviModel r).splitCenter (a r)).Normal]
  [∀ r, MeasurableSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
  [∀ r, BorelSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
  (μR : ∀ r, Measure (levi r ⧸ (chosenLeviModel r).splitCenter (a r)))
  [∀ r, (μR r).IsHaarMeasure] [∀ r, (μR r).IsInvInvariant]
  (d : ∀ r : SemistandardSpectralIndex i, CompactData r)
  {ZM : SemistandardSpectralIndex iM → CommGroupScheme (Spec (CommRingCat.of F))}
  (aM : ∀ q, (ZM q).toGrp ⟶ (chosenLeviModel q).scheme) (haM : ∀ q, IsSplitComponent (aM q))
  [∀ q, ((chosenLeviModel q).splitCenter (aM q)).Normal]
  [∀ q, MeasurableSpace (levi q ⧸ (chosenLeviModel q).splitCenter (aM q))]
  [∀ q, BorelSpace (levi q ⧸ (chosenLeviModel q).splitCenter (aM q))]
  (μQ : ∀ q, Measure (levi q ⧸ (chosenLeviModel q).splitCenter (aM q)))
  [∀ q, (μQ q).IsHaarMeasure] [∀ q, (μQ q).IsInvInvariant]
  (dM : ∀ q : SemistandardSpectralIndex iM, CompactData q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift each inner index and orbit, then use the common-compact evaluation
and normalization comparisons for the whole nested diagram. -/
theorem sourceNestedFourierCoverage :
    SourceNestedFourierCoverageStatement.{u, uV} p m hK hPK hKM hPMK ρ a ha μR d aM haM μQ dM := by
  intro hG hi hν hνM hspecial hspecialM hρ htrace hd hdM hμR hμQ t
  let q := t.1
  let extension := atInheritedTorus hG hi p m q
  let r := extension.val
  have lift : RationalSemistandardParabolicLift p m q r := extension.property.1
  let eL := lift.innerLeviPointsEquiv
  let eU := lift.innerRadicalPointsEquiv
  let mq := chosenLeviModel q
  let mr := chosenLeviModel r
  have hquotient : Measure.map (lift.finalLeviQuotientEquiv mq mr (aM q) (a r)
      (haM q) (ha r)) (μQ q) = μR r := by
    rw [hμQ, hμR]
    exact lift.finalLevi_sourceQuotientHaar_map mq mr (aM q) (a r) (haM q) (ha r) K hK KM hKM htrace
  let O := lift.liftedOrbitClass mq mr (aM q) (haM q) (a r) (ha r) (μQ q) (μR r) hquotient t.2
  let s : RationalSemistandardTheta.{u, uV} a ha μR := ⟨r, O⟩
  let πQ := orbitRepresentative mq (aM q) (haM q) (μQ q) t.2
  let πR := orbitRepresentative mr (a r) (ha r) (μR r) O
  have hsqQ := orbitRepresentative_isSquareIntegrable mq (aM q) (haM q) (μQ q) t.2
  have hsqR := orbitRepresentative_isSquareIntegrable mr (a r) (ha r) (μR r) O
  have hiM := isMaximalSplitTorus_semistandardLeviSplitTorus p m.represents m.closed hi
  obtain ⟨ΞQ, hEvalQ⟩ := fourierAnalyticAt hKM hPMK (ρ.restrict m.inclusion) mq (dM q) πQ
    _ (mq.splitCenter_le_center (aM q) (haM q)) (μQ q) m.reductive hiM hνM hspecialM
    (isClosedSubgroup_restrict_semistandardLevi ρ p m hρ) (hdM q) hsqQ
  obtain ⟨ΞR, hEvalR⟩ := fourierAnalyticAt hK hPK ρ mr (d r) πR
    _ (mr.splitCenter_le_center (a r) (ha r)) (μR r) hG hi hν hspecial hρ (hd r) hsqR
  let μI := intermediateRadicalHaar (r := r) m K hK
  let : LocallyCompactSpace (levi p) := (isClosed_levi_of_model m).locallyCompactSpace
  let : LocallyCompactSpace ((radical r).subgroupOf (levi p)) :=
    ((isClosed_radical r).preimage continuous_subtype_val).locallyCompactSpace
  let : SecondCountableTopology (levi p) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology ((radical r).subgroupOf (levi p)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : μI.IsHaarMeasure := intermediateRadicalHaar_isHaarMeasure m K hK
  refine ⟨s, ⟨{
    lift := lift
    leviEquiv := eL
    radicalEquiv := eU
    innerLeviHaar := subgroupCompactOpenHaar KM hKM (levi q) (isClosed_levi_of_model mq)
    liftedLeviHaar := subgroupCompactOpenHaar K hK (levi r) (isClosed_levi_of_model mr)
    innerRadicalHaar := subgroupCompactOpenHaar KM hKM (radical q) (isClosed_radical q)
    liftedRadicalHaar := subgroupCompactOpenHaar K hK (radical r) (isClosed_radical r)
    intermediateHaar := μI
    intermediate_sfinite := inferInstance
    intermediateModulus := intermediateModulus (r := r) m
    innerXi := ΞQ
    innerHeight := fun x => rationalHeight (F := F) (ρ.restrict m.inclusion) (x : rationalPoints m.scheme)
    liftedXi := ΞR
    liftedHeight := fun x => rationalHeight (F := F) ρ (x : rationalPoints G)
    innerEvaluation := hEvalQ
    liftedEvaluation := hEvalR
    constantTermModel := sourceConstantTermModelComparison K hK KM hKM htrace eL eU
      (fun l => Subtype.ext (lift.innerLeviPointsEquiv_coe l))
      (fun v => Subtype.ext (lift.innerRadicalPointsEquiv_coe v))
    transitivity := lift.sourceRadicalTransitivity hG hi hν K hK hspecial extension.property.2
    levi_measure := finalLeviHaar_measurePreserving p m hK hKM lift htrace
    orbit_match := ?_
    radical_integrability := ?_
  }⟩⟩
  · intro B
    have hmatch := lift.liftedOrbitClass_match mq mr (aM q) (haM q) (a r) (ha r)
      (μQ q) (μR r) hquotient (dM q) (d r) t.2 B
    rw [lift.finalLeviPointsEquiv_eq_leviEquiv mq] at hmatch
    exact hmatch
  · intro f g x l
    let : Nonempty (CompactOpenSubgroup (rationalPoints G)) := ⟨⟨K, hK⟩⟩
    let weights := rationalTranslationWeights K.isOpen hK hPK ρ
    exact hEvalR.constant_term_estimate.integrable_of_mem_schwartzSubmodule weights.pos weights.nonneg
      (Space.coe_mem (Space.translate weights _ _ f)) (lift.leviEquiv eL l)

end Langlands.HarishChandraSchwartz.RationalSemistandardParabolicLift
