import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakJacquetCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCommonLeviLiteralWeakLength
import Langlands.Representation.Jacquet.DynamicNormalizedJacquetCoefficient

/-! # The length of the weak Jacquet part at one contracting point -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Langlands.Aubert.General.RepresentedParabolic

private theorem repLength_unitaryWeightPart_congr_hom {M B V : Type*}
    [Group M] [TopologicalSpace M] [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M]
    [CommGroup B] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ M V) {j j' : B →* M} (e : j = j')
    (hj : ∀ b, j b ∈ Subgroup.center M) (hj' : ∀ b, j' b ∈ Subgroup.center M) :
    repLength (unitaryWeightPart j hj ρ).toRepresentation =
      repLength (unitaryWeightPart j' hj' ρ).toRepresentation := by
  subst j'
  rfl

private theorem length_cyclic_ordinaryJacquet_eq_normalizedJacquet
    {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {U M U' M' : Subgroup H} [LocallyCompactSpace M]
    (hU : IsClosed (U : Set H)) (hMU : M ≤ Subgroup.normalizer U)
    (hU' : IsClosed (U' : Set H)) (hMU' : M' ≤ Subgroup.normalizer U')
    (eU : U = U') (eM : M' = M) (z : M') (z' : M) (hz : MulEquiv.subgroupCongr eM z = z')
    (hj : ∀ a, zpowersHom M z' a ∈ Subgroup.center M)
    (hj' : ∀ a, zpowersHom M' z a ∈ Subgroup.center M') (π : SmoothRep.{0, u, uV} ℂ H) :
    repLength (unitaryWeightPart (zpowersHom M z') hj
      (normalizedActionOfModulus π.representation U M hMU
        (HaarModulus.closedRestrictCharacter U hU M hMU))).toRepresentation =
      repLength (unitaryWeightPart (zpowersHom M' z) hj'
        ((normalizedJacquetFunctor U' M' hU' hMU').obj π).representation).toRepresentation := by
  subst U' M' hz
  let P : (Multiplicative ℤ →* ℂˣ) → Prop := fun exponent => ∀ n, ‖(exponent n : ℂ)‖ = 1
  exact repLength_congr (selectedWeightEquiv (zpowersHom M z) hj' P
    (normalizedJacquetOrdinaryEquiv U M hU hMU π).symm)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean modelAffine modelTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {q : SemistandardSpectralIndex i} (rq : CocharacterPresentation hG q)
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : A.toGrp ⟶ (chosenLeviModel q).scheme} (ha : IsSplitComponent a)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The selected cyclic component at the dynamic contracting point is central. -/
theorem zpowersHom_dynamicCocharPoint_mem_center (t : Fˣ) (n : Multiplicative ℤ) :
    zpowersHom _ (dynamicCocharPoint rq.hom t) n ∈ Subgroup.center (dynamicLeviPoints rq.hom) :=
  Subgroup.mem_center_iff.mpr fun m =>
    ((dynamicCocharPoint_commute rq.hom t m).zpow_left n.toAdd).symm.eq

set_option maxHeartbeats 4200000 in
/-- The cyclic unitary part of the actual dynamic normalized Jacquet action
has the length of the full unitary split-component part of the literal module. -/
theorem repLength_dynamicCyclicWeakJacquet_eq_literal
    (π : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) (hπ : IsNormalizedExponentTempered hG π)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0)) :
    letI := hG.smooth
    repLength (unitaryWeightPart (zpowersHom _ (dynamicCocharPoint rq.hom t))
      (zpowersHom_dynamicCocharPoint_mem_center rq t)
      (normalizedActionOfModulus π.representation (unipotentPoints rq.hom)
        (dynamicLeviPoints rq.hom) (dynamicLeviPoints_le_normalizer_radical rq.hom)
        (dynamicParabolicModulus rq.hom))).toRepresentation =
      repLength (literalUnitaryJacquetPart q ha π).toRepresentation := by
  let := hG.smooth
  let m := chosenLeviModel q
  have : LocallyCompactSpace (levi q) :=
    (isClosed_rationalPoint_subgroup F q.levi m.inclusion m.represents m.closed).locallyCompactSpace
  have : LocallyCompactSpace (dynamicLeviPoints rq.hom) :=
    (RationalDynamicSource.isClosed_levi rq.hom).locallyCompactSpace
  have eU : unipotentPoints rq.hom = radical q :=
    congrArg SubgroupFunctor.rationalPointSubgroup rq.radical_eq
  let eL := rq.levi_eq_dynamicLeviPoints
  let J := normalizedJacquetFunctor (radical q) (levi q) (isClosed_radical q)
    (decomposition q).levi_le_normalizer
  let B := J.obj π
  have hB : B.IsAdmissible := by
    have hbasis := (hasOppositeIwahoriContractionBasis_cocharPoint rq.hom t ht)
      |>.hasIwahoriContractionBasis
    rw [eU, ← rq.levi_eq_dynamicLeviPoints] at hbasis
    exact isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction
      (radical q) (levi q) _ (isClosed_radical q) (decomposition q).levi_le_normalizer
      hbasis π hπ.isAdmissible
  have hrep : (Dynamic.centralizer rq.hom).IsRepresentedBy m.inclusion := by
    rw [rq.levi_eq]
    exact m.represents
  obtain ⟨c, hc⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer rq.hom hrep
  let cₜ := CocharacterUniformizer.cocharacterPoints F A c t
  let j := literalSplitComponentHom q a
  let z := j cₜ
  let k := zpowersHom (rationalPoints A.toGrp) cₜ
  have hz : MulEquiv.subgroupCongr eL z = dynamicCocharPoint rq.hom t := by
    apply Subtype.ext
    have h := splitComponentPointsMap_cocharacterPoints (𝟙 G) m.inclusion a c t
    rw [Category.comp_id, hc] at h
    exact h
  have hcomp : j.comp k = zpowersHom (levi q) z := by
    apply MonoidHom.ext
    intro n
    simp [j, k, z]
  have htest : ∀ exponent, IsGeneralizedEigencharacter (B.representation.comp j) exponent →
      ((∀ a, ‖(exponent a : ℂ)‖ = 1) ↔ ∀ n, ‖(exponent (k n) : ℂ)‖ = 1) := by
    intro exponent hη
    refine ⟨fun h n => h (k n), fun h => ?_⟩
    apply (norm_cocharacterPoints_eq_one_iff_isUnitary_of_literalJacquet q a ha rq c hc
      π hπ exponent hη t ht).mp
    simpa [k] using h (Multiplicative.ofAdd (1 : ℤ))
  let hj := literalSplitComponentHom_mem_center q a ha
  have hjz : ∀ n, zpowersHom (levi q) z n ∈ Subgroup.center (levi q) := by
    rw [← hcomp]
    exact fun n => hj (k n)
  have hLit : repLength (unitaryWeightPart (zpowersHom (levi q) z) hjz B.representation
      ).toRepresentation = repLength (literalUnitaryJacquetPart q ha π).toRepresentation := by
    calc
      _ = repLength (unitaryWeightPart (j.comp k) (fun n => hj (k n))
          B.representation).toRepresentation :=
        repLength_unitaryWeightPart_congr_hom B.representation hcomp.symm hjz _
      _ = _ := repLength_congr (unitaryWeightRestrictionEquiv j hj B.representation hB k htest)
  refine Eq.trans ?_ hLit
  exact length_cyclic_ordinaryJacquet_eq_normalizedJacquet
    (isClosed_unipotentPoints rq.hom) (dynamicLeviPoints_le_normalizer_radical rq.hom)
    (isClosed_radical q) (decomposition q).levi_le_normalizer eU eL z
    (dynamicCocharPoint rq.hom t) hz (zpowersHom_dynamicCocharPoint_mem_center rq t) hjz π

include ha in
set_option maxHeartbeats 4200000 in
/-- The weak part of the dynamic ordinary Jacquet module of a discrete-series
induction has length at most the number of common-Levi Weyl branches. -/
theorem repLength_dynamicCyclicWeakJacquet_le_card_commonLevi
    {p : SemistandardSpectralIndex i} (rp : CocharacterPresentation hG p)
    (hi : IsMaximalSplitTorus i) (hEq : q.levi = p.levi)
    (hpZ : torusCentralizer i ≤ p.levi) (hqZ : torusCentralizer i ≤ q.levi)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (aP : T.toGrp ⟶ (chosenLeviModel p).scheme) (haP : IsSplitComponent aP)
    [((chosenLeviModel p).splitCenter aP).Normal]
    [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter aP)]
    [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter aP)]
    (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter aP)) [mu.IsHaarMeasure]
    (A₀ : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
    (hsq : IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter aP)
      ((chosenLeviModel p).splitCenter_le_center aP haP) A₀.obj.representation mu)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0)) :
    letI := hG.smooth
    let I := (normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A₀.obj
    let D := dynamicCasselmanPairingData rq.hom t ht
    repLength (unitaryWeightPart (zpowersHom _ (dynamicCocharPoint rq.hom t))
      (zpowersHom_dynamicCocharPoint_mem_center rq t)
      (normalizedActionOfModulus I.representation D.Nbar D.M D.hMNbar
        (dynamicParabolicModulus rq.hom))).toRepresentation ≤
      (Nat.card (SemistandardWeylConjugacyQuotient i p.toLevi q.toLevi hpZ) : ℕ∞) := by
  let I := (normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A₀.obj
  have htemp : IsNormalizedExponentTempered hG I :=
    isNormalizedExponentTempered_normalizedInduction_literal hG p rp aP haP mu A₀ hsq
  have he := repLength_dynamicCyclicWeakJacquet_eq_literal rq (a := a) ha I htemp t ht
  exact he.le.trans (repLength_literalUnitaryJacquetPart_le_card_commonLevi
    hG hi p q rp rq hEq hpZ hqZ aP haP ha mu A₀ hsq)

end Langlands.HarishChandraSchwartz.RationalSemistandard
