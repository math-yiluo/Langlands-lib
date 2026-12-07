import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactSectionCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCommonLeviWeylSeparation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCyclicWeakJacquetLength
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDynamicInductionEquiv
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCovariance
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularConull
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakContinuedExpansion
import Langlands.Representation.Plancherel.DynamicRegularUnitaryInduction

/-! # The Weyl inducing objects for the pointwise weak expansion -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylDescent WeylOrbits WeylSections InvariantComparison Langlands.Induction Langlands.Jacquet
open ActualCommonLeviV3 (IsActualSplitCenter)
open ActualConjugateLeviCoherence (LeviNormalization)
open DynamicCommonLeviComposition (commonDecomposition)
open DynamicOppositeStandardIntertwining (normCharacters leviNormCharacters parameterHomeomorph)
open UnramifiedOperatorFamily

open private oppositeIndex oppositeIndex_levi oppositeLift
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

private theorem isNormalizerRegular_pullback_ambientEquiv
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M M' : Subgroup H} (f : H ≃* H) (e : M' ≃ₜ* M)
    (he : ∀ x : M', (e x : H) = f x) (A : SmoothRep.{0, u, uV} ℂ M)
    (hA : IsNormalizerRegular A) : IsNormalizerRegular (SmoothRep.pullback e A) := by
  have hmem (x : H) : x ∈ M' ↔ f x ∈ M := by
    refine ⟨fun hx => (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property, fun hx => ?_⟩
    let m : M := ⟨f x, hx⟩
    have h := he (e.symm m)
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    have hx' : x = (e.symm m : H) := f.injective h
    exact hx' ▸ (e.symm m).property
  intro k hk ⟨E⟩
  let k' : Subgroup.normalizer (M : Set H) := ⟨f k, by
    apply Subgroup.mem_normalizer_iff''.mpr
    intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    rw [← map_inv, ← map_mul, ← map_mul, ← hmem, ← hmem]
    exact Subgroup.mem_normalizer_iff''.mp k.property y⟩
  apply hA k' (fun h => hk ((hmem k).mpr h))
  refine ⟨Representation.Equiv.mk E.toLinearEquiv fun m => ?_⟩
  have h := E.isIntertwining' (e.symm m)
  change _ * A.representation (e (normalizerConjugation k (e.symm m))) =
    A.representation (e (e.symm m)) * _ at h
  have hc : e (normalizerConjugation k (e.symm m)) = normalizerConjugation k' m := by
    apply Subtype.ext
    rw [he]
    change f ((k : H)⁻¹ * (e.symm m : H) * k) = (f k)⁻¹ * (m : H) * (f k)
    rw [map_mul, map_mul, map_inv, ← he, ContinuousMulEquiv.apply_symm_apply]
  rwa [hc, ContinuousMulEquiv.apply_symm_apply] at h

section Dynamic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
set_option hygiene false in
local notation "dLevi" => DynamicOppositeStandardIntertwining.levi
set_option hygiene false in
local notation "closedRadical" => DynamicOppositeStandardIntertwining.radical_isClosed

set_option maxHeartbeats 1300000 in
private def changeNormalization {χ ψ : Cochar} (h : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    {B : SmoothRep.{0, u, uV} ℂ (dLevi χ)} (D : LeviNormalization χ B) :
    LeviNormalization ψ (changeRepresentation χ ψ h B) := by
  let e := leviChange χ ψ h
  apply pullbackNormalization e.symm D
  obtain ⟨Z, a, ha, hc⟩ := D.splitCenter
  refine ⟨Z, a ≫ (parameterChangeIso χ ψ h).hom, ha.comp_iso _, ?_⟩
  ext x
  rw [Subgroup.mem_comap, hc]
  simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [RationalPointFamily.rationalPoints_map_comp_apply]
    change parameterHomeomorph ψ _ = x
    rw [parameterHomeomorph_parameterChangeIso χ ψ h]
    change parameterHomeomorph χ _ = e.symm x at hz
    rw [hz, ContinuousMulEquiv.apply_symm_apply]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [RationalPointFamily.rationalPoints_map_comp_apply] at hz
    change parameterHomeomorph ψ _ = x at hz
    rw [parameterHomeomorph_parameterChangeIso χ ψ h] at hz
    change parameterHomeomorph χ _ = e.symm x
    rw [← hz, ContinuousMulEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
private theorem normalizedInduction_regular
    (χ : Cochar) (hG : IsConnectedReductive G)
    (B : SmoothRep.{0, u, uV} ℂ (dLevi χ)) (D : LeviNormalization χ B)
    (hB : IsNormalizerRegular B) :
    ((normalizedInductionFunctor (DynamicOppositeStandardIntertwining.decomposition χ)
      (closedRadical χ)).obj B).IsIrreducible := by
  let w : unramifiedCharacters (leviNormCharacters χ) := 1
  let E := twistEquivOfEqOne B w.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ w) rfl
  have hreg := isNormalizerRegular_of_iso (SmoothRep.mkIso E.symm) hB
  have hirr := DynamicRegularUnitaryInduction.normalizedInduction_isIrreducible_of_unitary_regular
    χ B D.center D.central D.quotientMeasure hG D.squareIntegrable D.irreducible D.splitCenter
    χ rfl w (fun x => by change ‖(1 : ℂ)‖ = 1; exact norm_one) hreg
  exact (isIrreducible_iff_of_equiv (normalizedInductionEquivOfEquiv
    (DynamicOppositeStandardIntertwining.decomposition χ) (closedRadical χ) E)).mp hirr

end Dynamic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme}
  {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p, CompactData p} (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  {t : RationalSemistandardTheta.{u, uV} a ha mu} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "rq" => C.presentation q
set_option hygiene false in
local notation "qbar" => oppositeIndex rq
set_option hygiene false in
local notation "ro" => (rq).oppositePresentation
set_option hygiene false in
local notation "ξ" => (ro).hom
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "g" => (compactPoint hP K n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "Bg" =>
  conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "I" => (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj A.val.obj
set_option hygiene false in
local notation "J" => normalizedInductionFunctor (DynamicOppositeStandardIntertwining.decomposition ξ)
  (DynamicOppositeStandardIntertwining.radical_isClosed ξ)

/-- Every branch has the centralizer of the canonical opposite cocharacter. -/
theorem weakJacquetBranch_centralizer :
    Dynamic.centralizer ξ = Dynamic.centralizer χg :=
  (ro).levi_eq.trans (conjugateAnchor_eq hP K (oppositeLift C n) (r).hom (r).levi_eq).symm

/-- The Weyl-conjugate inducing object on the common dynamic Levi of the
opposite parabolic. -/
abbrev weakJacquetBranch : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi ξ) :=
  changeRepresentation χg ξ (weakJacquetBranch_centralizer C n) Bg

/-- Its split-central Haar normalization is the conjugate of the source
normalization, read on the common Levi. -/
def weakJacquetBranch_normalization : LeviNormalization ξ (weakJacquetBranch C n A) :=
  changeNormalization (weakJacquetBranch_centralizer C n)
    (conjugateNormalization
      (representativeNormalization (chosenLeviModel t.1) r (base a ha mu t) (C.normalization t) A) g)

set_option hygiene false in
local notation "B" => weakJacquetBranch C n A
set_option hygiene false in
local notation "Bo" => SmoothRep.pullback (leviPullback hP K (oppositeLift C n)) A.val.obj

set_option maxHeartbeats 1200000 in
/-- The conjugate-point pullback and the branch on the canonical dynamic
Levi induce the same action on the original carrier. -/
def weakJacquetBranch_equiv_literal :
    (SmoothRep.pullback (ro).literalLeviHomeomorph Bo).representation.Equiv (B).representation := by
  let E := WeylComparison.dynamicConjugateInducingEquiv r ro hP K (oppositeLift C n) A.val.obj
  let E₁ := (WeylSections.dynamicInducingPullbackEquiv r A.val.obj).symm
  let E₂ := (SmoothRep.pullbackFunctor (leviConjugation (r).hom g).symm).mapIso (SmoothRep.mkIso E₁)
  let E₃ := (SmoothRep.pullbackFunctor (leviChange χg ξ (weakJacquetBranch_centralizer C n)).symm).mapIso E₂
  exact E.trans (SmoothRep.equivOfIso E₃)

set_option maxHeartbeats 1400000 in
private theorem weakJacquetBranch_normalizerRegular (hA : IsNormalizerRegular A.val.obj) :
    IsNormalizerRegular (B) := by
  let e := ((ro).literalLeviHomeomorph.trans (leviPullback hP K (oppositeLift C n)))
  let E : (SmoothRep.pullback e A.val.obj).representation.Equiv
      (SmoothRep.pullback (ro).literalLeviHomeomorph Bo).representation :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ A.val.obj) fun _ => rfl
  apply isNormalizerRegular_of_iso (SmoothRep.mkIso (E.trans (weakJacquetBranch_equiv_literal C n A)))
  exact isNormalizerRegular_pullback_ambientEquiv (MulAut.conj g⁻¹) e
    (fun x => by
      change g⁻¹ * ((ro).literalLeviHomeomorph x : rationalPoints G) * g =
        g⁻¹ * (x : rationalPoints G) * (g⁻¹)⁻¹
      rw [(ro).literalLeviHomeomorph_coe, inv_inv]) A.val.obj hA

include d in
/-- The literal normalized induction of the source representative is admissible. -/
theorem weakExpansion_sourceAdmissible : (I).IsAdmissible := by
  let := compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
    (d t.1).isCompact (d t.1).factorization_mem
  exact normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
    (d t.1).projection_continuous A.val.obj A.val.property.2

include C in
set_option maxHeartbeats 1700000 in
private theorem weakExpansion_sourceIrreducible (hA : IsNormalizerRegular A.val.obj) :
    (I).IsIrreducible := by
  let Dr := representativeNormalization (chosenLeviModel t.1) r (base a ha mu t)
    (C.normalization t) A
  let E := (WeylSections.dynamicInducingPullbackEquiv r A.val.obj).symm
  have hreg := isNormalizerRegular_pullback_ambientEquiv (MulEquiv.refl (rationalPoints G))
    (r).literalLeviHomeomorph (r).literalLeviHomeomorph_coe A.val.obj hA
  have hreg' := isNormalizerRegular_of_iso (SmoothRep.mkIso E) hreg
  have hi := normalizedInduction_regular (r).hom hG _ Dr hreg'
  exact (isIrreducible_iff_of_equiv ((r).normalizedInductionEquivDynamic A.val.obj |>.trans
    (normalizedInductionEquivOfEquiv (DynamicOppositeStandardIntertwining.decomposition (r).hom)
      (DynamicOppositeStandardIntertwining.radical_isClosed (r).hom) E))).mpr hi

set_option maxHeartbeats 2900000 in
/-- At a normalizer-regular inducing object, the source induction is
equivalent to each Weyl branch via the coefficient identity of the actual
comparison. -/
theorem weakJacquetBranch_nonempty_equiv (hA : IsNormalizerRegular A.val.obj) :
    Nonempty ((I).representation.Equiv ((J).obj (B)).representation) := by
  let o := qbar
  let no := oppositeLift C n
  let E := ((ro).normalizedInductionEquivDynamic Bo).trans
    (normalizedInductionEquivOfEquiv (DynamicOppositeStandardIntertwining.decomposition ξ)
      (DynamicOppositeStandardIntertwining.radical_isClosed ξ) (weakJacquetBranch_equiv_literal C n A))
  have hbranch : ((J).obj (B)).IsIrreducible :=
    normalizedInduction_regular ξ hG (B) (weakJacquetBranch_normalization C n A)
      (weakJacquetBranch_normalizerRegular C n A hA)
  have hIo := (isIrreducible_iff_of_equiv E).mpr hbranch
  obtain ⟨Eo⟩ := nonempty_equiv_normalizedInduction_of_actualFamily (chosenLeviModel t.1)
    (d t.1) r (base a ha mu t) (C.normalization t) (chosenLeviModel o)
    (d o) (C.presentation o) hP no (C.sameCompact t.1 o)
    (C.fiberComparison t o no) (C.fiberComparison_isActual t o no) A
    (weakExpansion_sourceIrreducible C A hA) hIo
  exact ⟨Eo.trans E⟩

set_option maxHeartbeats 1500000 in
/-- Distinct classes of Weyl lifts give inequivalent branches of a
normalizer-regular inducing object. -/
theorem weakJacquetBranch_inequivalent (hEq : q.levi = t.1.levi)
    (hA : IsNormalizerRegular A.val.obj) (n' : C.Lift t q)
    (hne : liftClass (d t.1) hP n ≠ liftClass (d t.1) hP n') :
    IsEmpty ((B).representation.Equiv (weakJacquetBranch C n' A).representation) := by
  have ho : (qbar).levi = q.levi := oppositeIndex_levi rq
  have hL : (qbar).toLevi = q.toLevi := Subtype.ext ho
  have hne' : liftClass (d t.1) hP (oppositeLift C n) ≠
      liftClass (d t.1) hP (oppositeLift C n') := by
    intro he
    apply hne
    apply (liftClass_eq_iff (d t.1) hP n n').mpr
    have hm := (liftClass_eq_iff (d t.1) hP (oppositeLift C n) (oppositeLift C n')).mp he
    change (QuotientGroup.mk n'.val : relativeWeylGroup i) *
      (QuotientGroup.mk n.val : relativeWeylGroup i)⁻¹ ∈
        semistandardLeviRelativeWeylSubgroup i (qbar).toLevi at hm
    rwa [hL] at hm
  have he := commonLevi_conjugates_inequivalent hP (C.centralizer_le qbar) (ho.trans hEq)
    (d t.1) A.val.obj hA (oppositeLift C n) (oppositeLift C n') hne'
  refine ⟨fun f => he.false ?_⟩
  let e := (weakJacquetBranch_equiv_literal C n A).trans
    (f.trans (weakJacquetBranch_equiv_literal C n' A).symm)
  exact Representation.Equiv.mk e.toLinearEquiv fun l => by
    apply LinearMap.ext
    intro x
    let m := (ro).literalLeviHomeomorph.symm l
    let f (z : levi qbar) : Prop :=
      e.toLinearEquiv ((Bo).representation z x) =
        (SmoothRep.pullback (leviPullback hP K (oppositeLift C n')) A.val.obj).representation z
          (e.toLinearEquiv x)
    have hl : f ((ro).literalLeviHomeomorph m) :=
      LinearMap.congr_fun (e.isIntertwining' m) x
    exact ((ro).literalLeviHomeomorph.apply_symm_apply l : (ro).literalLeviHomeomorph m = l) ▸ hl

set_option maxHeartbeats 1700000 in
/-- The length of the source induction's cyclic weak Jacquet part is
bounded by the cardinality of the Weyl quotient for the target index. -/
theorem weakExpansion_sourceLength
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (hi : IsMaximalSplitTorus i) (hEq : q.levi = t.1.levi)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) :
    letI := hG.smooth
    let D := dynamicCasselmanPairingData ξ τ hτ
    repLength (unitaryWeightPart (zpowersHom _ (dynamicCocharPoint ξ τ))
      (zpowersHom_dynamicCocharPoint_mem_center (ro) τ)
      (normalizedActionOfModulus (I).representation D.Nbar D.M D.hMNbar
        (dynamicParabolicModulus ξ))).toRepresentation ≤
      (Nat.card (SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi hP) : ℕ∞) := by
  have ho : (qbar).levi = q.levi := oppositeIndex_levi rq
  have hL : (qbar).toLevi = q.toLevi := Subtype.ext ho
  have h := repLength_dynamicCyclicWeakJacquet_le_card_commonLevi (ro) (a := a qbar) (ha qbar)
    r hi (ho.trans hEq) hP (C.centralizer_le qbar) (a t.1) (ha t.1) (mu t.1) A.val
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A) τ hτ
  dsimp only at h ⊢
  exact h.trans_eq (congrArg
    (fun L => (Nat.card (SemistandardWeylConjugacyQuotient i t.1.toLevi L hP) : ℕ∞)) hL)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
