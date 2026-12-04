import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCommonLeviWeakLength
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardUnitaryJacquetComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralSubgroupSquareIntegrabilityTransfer
import Langlands.Representation.Exponents.TemperedInductionUnitaryReciprocityReduction
import Langlands.Representation.Exponents.LeviInductionNormalizedTemperedProof
import Langlands.Representation.Exponents.SquareIntegrableNormalizedTemperedProof
import Langlands.Representation.Plancherel.SquareIntegrableCentralPullback

/-! # The common-Levi length bound on the literal normalized Jacquet module -/

noncomputable section

universe u uV w w'

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Langlands.Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

private local instance literalLengthLeviAffine (q : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel q).scheme.X.hom := (chosenLeviModel q).reductive.isAffineHom

private theorem exists_fullCenterHaar_of_pullback
    {H J : Type u} [Group H] [Group J] [TopologicalSpace H] [TopologicalSpace J]
    [IsTopologicalGroup J] [LocallyCompactSpace H]
    [SecondCountableTopology H] [NonarchimedeanGroup H]
    (e : H ≃ₜ* J) (C : Subgroup J) [C.Normal] (hC : C ≤ Subgroup.center J)
    [MeasurableSpace (J ⧸ C)] [BorelSpace (J ⧸ C)]
    [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]
    (mu : Measure (J ⧸ C)) [mu.IsHaarMeasure]
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := J))
    (hsq : IsSquareIntegrableModCentralSubgroup C hC π.obj.representation mu) :
    ∃ (haar : Measure (H ⧸ Subgroup.center H)) (_ : haar.IsHaarMeasure),
      IsSquareIntegrableModCenter (IrreducibleAdmissibleRep.pullback e π).obj.representation
        haar := by
  let C' := C.comap e.toMonoidHom
  let : MeasurableSpace (H ⧸ C') := borel _
  let : BorelSpace (H ⧸ C') := ⟨rfl⟩
  let hC' := centralSubgroup_comap_le_center e C hC
  let mu' := centralSubgroupPullbackMeasure e C mu
  let π' := IrreducibleAdmissibleRep.pullback e π
  have hsq' : IsSquareIntegrableModCentralSubgroup C' hC' π'.obj.representation mu' :=
    isSquareIntegrableModCentralSubgroup_pullback e C mu hC π.obj.representation hsq
  have hcof := compactOpenCofinal_of_nonarchimedean H
  exact ⟨centralSubgroupFullQuotientMeasure C' hC' mu',
    centralSubgroupFullQuotientMeasure_isHaar C' hC' hcof
      π'.obj.representation π'.property.1 mu' hsq',
    isSquareIntegrableModCenter_fullQuotientMeasure C' hC' hcof
      π'.obj.representation π'.property.1 mu' hsq'⟩

set_option maxHeartbeats 2400000 in
/-- The represented normalized induction of the pulled-back inducing data is
the normalized induction on the literal semistandard subgroups. -/
def representedLeviInductionEquivLiteral (p : SemistandardSpectralIndex i)
    {P M N : GroupScheme (Spec (CommRingCat.of F))}
    (pp : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup pp) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
    (eP : pointImage pp = parabolic p) (eM : pointImage (l ≫ pp) = levi p)
    (eU : pointImage (r ≫ pp) = radical p) (τ : SmoothRep.{0, u, uV} ℂ (levi p)) :
    letI := leviPointTopology l hl
    haveI := leviPoints_nonarchimedeanGroup pp l hp hl
    Representation.Equiv
      ((leviInductionFunctor pp l r hp hr hl hmul).obj
        (SmoothRep.pullback ((leviPointsEquiv pp l hp hl).trans
          (subgroupCongrContinuous eM.symm).symm) τ)).representation
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj τ).representation := by
  let := leviPointTopology l hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  let e := leviPointsEquiv pp l hp hl
  let c := (subgroupCongrContinuous eM.symm).symm
  let pullbackIso := pullbackPullbackIso e c (e.trans c) (fun _ => rfl) τ
  let induct := leviInductionFunctor pp l r hp hr hl hmul
  let ETransport := SmoothRep.equivOfIso (induct.mapIso pullbackIso.symm)
  let hrep := isSemidirectDecomposition_pointImage pp l r hp.isClosedSubgroup hr hmul
  let hUrep := isClosed_pointImage_comp pp r hp.isClosedSubgroup hr.1.isClosedSubgroup
  let ESubgroup := normalizedInductionSubgroupCongrEquiv (decomposition p) (isClosed_radical p)
    hrep hUrep eP.symm eM.symm eU.symm τ
  exact (ETransport.trans (literalLeviInductionEquiv pp l r hp hl hr hmul
    (SmoothRep.pullback c τ))).trans ESubgroup.symm

set_option maxHeartbeats 2400000 in
private theorem repLength_literalUnitaryJacquetPart_eq_of_equiv
    (q : SemistandardSpectralIndex i) {Q U : GroupScheme (Spec (CommRingCat.of F))}
    (qq : Q ⟶ G) (lQ : (chosenLeviModel q).scheme ⟶ Q) (rQ : U ⟶ Q)
    (hq : IsParabolicSubgroup qq) (hlQ : IsRationalLeviSubgroup lQ)
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication lQ rQ))
    (hleQ : lQ ≫ qq = (chosenLeviModel q).inclusion)
    (eUQ : pointImage (rQ ≫ qq) = radical q)
    {B : CommGroupScheme (Spec (CommRingCat.of F))}
    {aQ : B.toGrp ⟶ (chosenLeviModel q).scheme} (haQ : IsSplitComponent aQ)
    (ρ₀ : SmoothRep.{0, u, w} ℂ (rationalPoints G))
    (ρ₁ : SmoothRep.{0, u, w'} ℂ (rationalPoints G))
    (E : ρ₀.representation.Equiv ρ₁.representation) :
    letI := leviPointTopology lQ hlQ
    repLength (literalUnitaryJacquetPart q haQ ρ₁).toRepresentation =
      repLength (leviUnitaryJacquetModule qq lQ rQ hq hlQ hrQ hmulQ haQ ρ₀).representation := by
  let := leviPointTopology lQ hlQ
  have hl := repLength_literalUnitaryJacquetPart_eq q haQ qq lQ rQ hq hlQ hrQ hmulQ hleQ eUQ ρ₁
  have he := repLength_congr (leviUnitaryJacquetModuleEquivOfEquiv
    qq lQ rQ hq hlQ hrQ hmulQ haQ ρ₀ ρ₁ E)
  exact hl.trans he.symm

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (p q : SemistandardSpectralIndex i) (rp : CocharacterPresentation hG p)
  (rq : CocharacterPresentation hG q) (hEq : q.levi = p.levi)
  (hpZ : torusCentralizer i ≤ p.levi) (hqZ : torusCentralizer i ≤ q.levi)
  {A B : CommGroupScheme (Spec (CommRingCat.of F))}
  (a : A.toGrp ⟶ (chosenLeviModel p).scheme) (ha : IsSplitComponent a)
  {aQ : B.toGrp ⟶ (chosenLeviModel q).scheme} (haQ : IsSplitComponent aQ)

set_option hygiene false in
local notation "C" => (chosenLeviModel p).splitCenter a

include hG hi rp rq hEq hqZ in
set_option maxHeartbeats 4200000 in
/-- The ordinary unitary Jacquet module of the induction of a discrete
series along a semistandard parabolic with the same Levi has length at
most the cardinality of the common-Levi Weyl quotient. -/
theorem repLength_literalUnitaryJacquetPart_le_card_commonLevi
    [(C).Normal] [MeasurableSpace (levi p ⧸ C)] [BorelSpace (levi p ⧸ C)]
    (mu : Measure (levi p ⧸ C)) [mu.IsHaarMeasure]
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
    (hsq : IsSquareIntegrableModCentralSubgroup C
      ((chosenLeviModel p).splitCenter_le_center a ha) π.obj.representation mu) :
    repLength (literalUnitaryJacquetPart q haQ
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj π.obj)
        ).toRepresentation ≤
      (Nat.card (SemistandardWeylConjugacyQuotient i p.toLevi q.toLevi hpZ) : ℕ∞) := by
  let mP := chosenLeviModel p
  let mQ := chosenLeviModel q
  obtain ⟨P, N, pp, l, r, hp, hl, hr, hmul, hle, hPp, hPr⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rp.hom mP.inclusion mP.closed
      (mP.represents.2.trans rp.levi_eq.symm)
  obtain ⟨Q, U, qq, lQ, rQ, hq, hlQ, hrQ, hmulQ, hleQ, _, hQr⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rq.hom mQ.inclusion mQ.closed
      (mQ.represents.2.trans rq.levi_eq.symm)
  have hM : p.levi.IsRepresentedBy (l ≫ pp) := hle ▸ mP.represents
  have hL : q.levi.IsRepresentedBy (lQ ≫ qq) := hleQ ▸ mQ.represents
  have eP : pointImage pp = parabolic p := by
    rw [pointImage_eq_range_carrier, hPp, rp.parabolic_eq]
  have eM : pointImage (l ≫ pp) = levi p := by
    rw [pointImage_eq_range_carrier, hM.2]
  have eU : pointImage (r ≫ pp) = radical p := by
    rw [pointImage_eq_range_carrier, hPr, rp.radical_eq]
  have eUQ : pointImage (rQ ≫ qq) = radical q := by
    rw [pointImage_eq_range_carrier, hQr, rq.radical_eq]
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace pp l hp hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  have : SecondCountableTopology (rationalPoints mP.scheme) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable F mP.scheme mP.reductive
  let ePModel := leviPointsEquiv pp l hp hl
  let ePLiteral := (subgroupCongrContinuous eM.symm).symm
  let e := ePModel.trans ePLiteral
  let πM := IrreducibleAdmissibleRep.pullback e π
  let : MeasurableSpace (rationalPoints mP.scheme ⧸ Subgroup.center (rationalPoints mP.scheme)) :=
    borel _
  let : BorelSpace (rationalPoints mP.scheme ⧸ Subgroup.center (rationalPoints mP.scheme)) :=
    ⟨rfl⟩
  obtain ⟨muZ, hhaarZ, hsqZ⟩ := exists_fullCenterHaar_of_pullback e C
    (mP.splitCenter_le_center a ha) mu π hsq
  let : muZ.IsHaarMeasure := hhaarZ
  let := leviPointTopology lQ hlQ
  let ρ₀ := (leviInductionFunctor pp l r hp hr hl hmul).obj πM.obj
  let ρ₁ := (normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj π.obj
  let EInd : ρ₀.representation.Equiv ρ₁.representation :=
    representedLeviInductionEquivLiteral p pp l r hp hl hr hmul eP eM eU π.obj
  let length₀ := repLength (leviUnitaryJacquetModule qq lQ rQ hq hlQ hrQ hmulQ haQ ρ₀).representation
  let cardW : ℕ∞ := Nat.card (SemistandardWeylConjugacyQuotient i p.toLevi q.toLevi hpZ)
  have hlenc : length₀ ≤ cardW :=
    repLength_leviUnitaryJacquetModule_le_card_commonLevi p q pp l r hp hl hr hmul
      qq lQ rQ hq hlQ hrQ hmulQ hM hL hEq hi hpZ hqZ hG aQ haQ muZ πM.obj πM.property.1 hsqZ
  have hliteral := repLength_literalUnitaryJacquetPart_eq_of_equiv q qq lQ rQ hq hlQ hrQ hmulQ
    hleQ eUQ haQ ρ₀ ρ₁ EInd
  change repLength (literalUnitaryJacquetPart q haQ ρ₁).toRepresentation ≤ cardW
  refine le_trans (le_of_eq ?_) hlenc
  exact hliteral

include hG rp in
set_option maxHeartbeats 3200000 in
/-- Normalized induction of a discrete series from the literal semistandard
Levi satisfies the normalized-exponent temperedness condition. -/
theorem isNormalizedExponentTempered_normalizedInduction_literal
    [(C).Normal] [MeasurableSpace (levi p ⧸ C)] [BorelSpace (levi p ⧸ C)]
    (mu : Measure (levi p ⧸ C)) [mu.IsHaarMeasure]
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
    (hsq : IsSquareIntegrableModCentralSubgroup C
      ((chosenLeviModel p).splitCenter_le_center a ha) π.obj.representation mu) :
    IsNormalizedExponentTempered hG
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj π.obj) := by
  let m := chosenLeviModel p
  obtain ⟨P, N, pp, l, r, hp, hl, hr, hmul, hle, hPp, hPr⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rp.hom m.inclusion m.closed
      (m.represents.2.trans rp.levi_eq.symm)
  have hM : p.levi.IsRepresentedBy (l ≫ pp) := hle ▸ m.represents
  have eP : pointImage pp = parabolic p := by
    rw [pointImage_eq_range_carrier, hPp, rp.parabolic_eq]
  have eM : pointImage (l ≫ pp) = levi p := by
    rw [pointImage_eq_range_carrier, hM.2]
  have eU : pointImage (r ≫ pp) = radical p := by
    rw [pointImage_eq_range_carrier, hPr, rp.radical_eq]
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace pp l hp hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  have : SecondCountableTopology (rationalPoints m.scheme) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable F m.scheme m.reductive
  let e := (leviPointsEquiv pp l hp hl).trans (subgroupCongrContinuous eM.symm).symm
  let πM := IrreducibleAdmissibleRep.pullback e π
  let : MeasurableSpace (rationalPoints m.scheme ⧸ Subgroup.center (rationalPoints m.scheme)) :=
    borel _
  let : BorelSpace (rationalPoints m.scheme ⧸ Subgroup.center (rationalPoints m.scheme)) :=
    ⟨rfl⟩
  obtain ⟨muZ, hhaarZ, hsqZ⟩ := exists_fullCenterHaar_of_pullback e C
    (m.splitCenter_le_center a ha) mu π hsq
  let : muZ.IsHaarMeasure := hhaarZ
  have htempM : IsNormalizedExponentTempered hl.isConnectedReductive πM.obj :=
    squareIntegrableNormalizedTempered F m.scheme hl.isConnectedReductive muZ πM.obj hsqZ
  let B := (leviInductionFunctor pp l r hp hr hl hmul).obj πM.obj
  have htempB : IsNormalizedExponentTempered hG B :=
    leviInductionNormalizedTempered F G hG P m.scheme N pp l r hp hl hr hmul πM.obj htempM
  let E := representedLeviInductionEquivLiteral p pp l r hp hl hr hmul eP eM eU π.obj
  exact isNormalizedExponentTempered_of_equiv E htempB

end Langlands.HarishChandraSchwartz.RationalSemistandard
