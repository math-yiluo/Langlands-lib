import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionActual
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionGluing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylParameter
import Langlands.Representation.Plancherel.ActualConjugateLeviSmoothness

/-! # Smoothness of the Weyl comparison in compatible compact charts -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open DynamicOppositeStandardIntertwining (normCharacters)
open ActualCommonLeviCompactTensor (compactFiber)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (m' : LeviModel q) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "Gpts" => RationalPoint F G.X
set_option hygiene false in
local notation "gD" => (@Subtype.val Gpts
  (fun x => @Membership.mem Gpts
    (@OpenSubgroup Gpts _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace)
    (@SetLike.instMembership _ _ (@OpenSubgroup.instSetLike _ _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace))
    K x) nK)
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso gD).hom)
set_option hygiene false in
local notation "hχg" => conjugateAnchor_eq hP K n χ r.levi_eq
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter χ gD
set_option hygiene false in
local notation "B" => dynamicInducing r π.obj
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ gD B
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "V" => compactFiber χ K (P₀).cocharacter (P₀).centralizer_eq B
set_option hygiene false in
local notation "W" => compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq Bg
set_option hygiene false in
local notation "πg" => conjugateBase hP K n π
set_option hygiene false in
local notation "c" => conjugateUnitaryCoordinates m m' hP K n
set_option hygiene false in
local notation "zS" => dynamicSourceParameter χ r.levi_eq m m' hP K n

/-- The given source quotient normalization admits a certified comparison
on the base inducing representation, with conjugate target Haar. -/
theorem nonempty_baseActualComparison (h : HasIntrinsicSourceNormalization d π r D) :
    Nonempty (ActualComparison χ hG B K d.isCompact nK D
      (conjugateNormalization D gD) P₀ P₁) := by
  exact existenceLaw χ hG B K d.isCompact D
    ⟨⟨S, i, r.cocharacter, rfl, h.1⟩, h.2⟩ nK _ P₀ P₁
    (by with_reducible_and_instances exact compatibleHaar_conjugateNormalization D K nK)

variable
  (U : ActualComparison χ hG B K d.isCompact nK D (conjugateNormalization D gD) P₀ P₁)

private def baseDynamicFamily :
    ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ gD B K K P₀ P₁ := by
  with_reducible_and_instances exact U.val

/-- A certified comparison of the base inducing object in the dynamic compact
charts of the source and the target. -/
def baseCompactComparison (z : unitaryUnramifiedCharacters (normCharacters χ)) :
    V →ₗ[ℂ] W :=
  chartValue (unitaryChart χ hG B K d.isCompact P₀)
    (fun w => unitaryChart χg hG Bg K d.isCompact P₁ (zg w))
    (fun w => (baseDynamicFamily d d' hP n π r r' hK D U w).toLinearMap) z

/-- Applying the base comparison after taking the source compact chart
gives the target chart of the certified comparison value. -/
theorem baseCompactComparison_chart (z : unitaryUnramifiedCharacters (normCharacters χ))
    (x : ActualCommonLeviCoherence.fiber χ B K P₀ z) :
    baseCompactComparison d d' hP n π r r' hK D U z
        (unitaryChart χ hG B K d.isCompact P₀ z x) =
      unitaryChart χg hG Bg K d.isCompact P₁ (zg z)
        (by with_reducible_and_instances exact U.val z x) := by
  let cS := unitaryChart χ hG B K d.isCompact P₀ z
  let cT := unitaryChart χg hG Bg K d.isCompact P₁ (zg z)
  let f := baseDynamicFamily d d' hP n π r r' hK D U z
  change cT (f (cS.symm (cS x))) = cT (f x)
  exact congrArg (fun y => cT (f y)) (cS.symm_apply_apply x)

set_option maxHeartbeats 1500000 in
private theorem baseCompactComparison_finiteSmoothFamilies_iff
    (R : (Fin (rationalImageRank m'.scheme) → Circle) → V) :
    (fun z => baseCompactComparison d d' hP n π r r' hK D U (zS z) (R z)) ∈
        finiteSmoothFamilies _ W ↔ R ∈ finiteSmoothFamilies _ V := by
  let e := dynamicUnitaryCoordinates χg hχg m'
  have he := dynamicUnitaryCoordinates_hasLaurent χg hχg m'
  have hz (z : Fin (rationalImageRank m'.scheme) → Circle) : zg (zS z) = e.symm z := by
    with_reducible_and_instances
    exact dynamicSourceParameter_conjugate χ r.levi_eq m m' hP K n z
  unfold baseCompactComparison
  exact actualComparison_finiteSmoothFamilies_iff χ hG B K d.isCompact nK P₀ D
    (conjugateNormalization D gD) P₁ (baseDynamicFamily d d' hP n π r r' hK D U)
    (by
      unfold baseDynamicFamily
      with_reducible_and_instances exact U.property) e he zS hz R

variable
  (eS : ProductInducedCompactPicture (decomposition p) K π.obj ≃ₗ[ℂ] V)
  (eT : ProductInducedCompactPicture (decomposition q) d'.compact (πg).obj ≃ₗ[ℂ] W)
  (T : ComparisonFamily m d hP n π)
  (hT : IsActualFamily m d d' hP n π r r' hK D T)

set_option hygiene false in
local notation "L" => orbitSectionEquiv m m' d hP n π T
  (fun A => actualFamily_bijective m d d' hP n π r r' hK D A T hT)
set_option hygiene false in
local notation "Coherent" =>
  coherentProductInducedOrbitSections m.normCharacters π (decomposition p) (isClosed_radical p)

/-- A compact-chart identification of the fiber action yields a realizing
equivalence of smooth orbit sections. -/
theorem exists_realizes_of_dynamicCompactRestriction
    (hN : InducingNaturality m d hP n π T)
    (hC : ∀ (v : OrbitSections m π), v ∈ Coherent → ∀ z,
      eT (orbitCompactRestriction m' d' πg (L v) z) =
        baseCompactComparison d d' hP n π r r' hK D U (zS z)
          (eS (orbitCompactRestriction m d π v ((c).symm z)))) :
    ∃ E, Realizes m m' d d' hP n π T E := by
  apply exists_realizes_of_compactRestriction m m' d hP n π T
    (fun A => actualFamily_bijective m d d' hP n π r r' hK D A T hT) d' hN
  intro v hv
  let R := orbitCompactRestriction m d π v
  let R' := orbitCompactRestriction m' d' πg (L v)
  let Q := R ∘ (c).symm
  have ht := (mem_finiteSmoothFamilies_linearEquiv_iff R' eT).symm
  rw [funext (hC v hv)] at ht
  exact ht.trans ((baseCompactComparison_finiteSmoothFamilies_iff m m' d d' hP n π r r' hK D U
    (fun z => eS (Q z))).trans ((mem_finiteSmoothFamilies_linearEquiv_iff Q eS).trans
    (mem_finiteSmoothFamilies_conjugateUnitaryCoordinates_iff m m' hP K n R)))

section ParameterFibers

set_option hygiene false in
local notation "sourceParameterRep" z:max => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv ((c).symm z)
set_option hygiene false in
local notation "sourceCompactAt" z:max => parameterFiberCompactEquiv m d π ((c).symm z)
set_option hygiene false in
local notation "targetCompactAt" z:max => parameterFiberCompactEquiv m' d' πg z
set_option hygiene false in
local notation "transportAt" z:max =>
  productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
    (conjugateParameterInducingEquiv m m' hP K n π z)

include hT in
/-- Compatibility of the pointwise comparison with the two compact charts
on literal parameter fibers gives a realizing smooth section equivalence. -/
theorem exists_realizes_of_dynamicCompactFibers
    (hN : InducingNaturality m d hP n π T)
    (hF : ∀ (z : Fin (rationalImageRank m'.scheme) → Circle)
        (x : orbitFiber (sourceParameterRep z).val),
      eT ((targetCompactAt z) ((transportAt z) (T (sourceParameterRep z) x))) =
        baseCompactComparison d d' hP n π r r' hK D U (zS z)
          (eS ((sourceCompactAt z) x))) :
    ∃ E, Realizes m m' d d' hP n π T E := by
  apply exists_realizes_of_dynamicCompactRestriction m m' d d' hP n π r r' hK D U eS eT T hT hN
  intro v hv z
  let H := fun A => actualFamily_bijective m d d' hP n π r r' hK D A T hT
  have hv' := (orbitSectionEquiv_coherent_iff m m' d hP n π T H hN v).mpr hv
  let A := sourceParameterRep z
  let A' := conjugateRepresentative hP K n m m' π A
  have h₀ := orbitCompactRestriction_apply_of_equiv m' d' πg z (L v) hv'
    A' (conjugateParameterInducingEquiv m m' hP K n π z)
  have h₁ := orbitSectionEquiv_apply m m' d hP n π T H v A
  have h₂ := orbitCompactRestriction_apply m d π ((c).symm z) v
  calc
    _ = eT ((targetCompactAt z) ((transportAt z) (L v A'))) := congrArg eT h₀
    _ = eT ((targetCompactAt z) ((transportAt z) (T A (v A)))) :=
      congrArg (fun w => eT ((targetCompactAt z) ((transportAt z) w))) h₁
    _ = baseCompactComparison d d' hP n π r r' hK D U (zS z)
        (eS ((sourceCompactAt z) (v A))) :=
      hF z (v A)
    _ = _ := congrArg (fun w => baseCompactComparison d d' hP n π r r' hK D U
      (zS z) (eS w)) h₂.symm

end ParameterFibers

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
