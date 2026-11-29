import Langlands.Representation.Plancherel.ActualConjugateLeviComparisonRegularity
import Langlands.Representation.Plancherel.ActualCommonLeviCoherenceProof
import Langlands.Representation.Plancherel.LocallyRegularOperatorSections

/-! # Finite smoothness of actual comparisons in their compact charts -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types true

universe u uV uJ

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel

open Aubert.General Induction StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact ActualCommonLeviTensor
open ActualCommonLeviCompactTensor
open ActualConjugateLeviTwist ActualConjugateLeviFiberTransport
open ActualParabolicTranslation ActualParabolicUnitaryTranslation

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  ActualConjugateLeviCoherence.LeviNormalization.normal
  ActualConjugateLeviCoherence.LeviNormalization.quotientMeasurable
  ActualConjugateLeviCoherence.LeviNormalization.quotientBorel
  ActualConjugateLeviCoherence.LeviNormalization.quotientHaar
  ActualConjugateLeviCoherence.LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
set_option hygiene false in
local notation "Gpts" => RationalPoint F G.X

namespace ActualCommonLeviCoherence

open ActualCommonLeviV3 ActualConjugateLeviCoherence

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (K : OpenSubgroup Gpts) (hK : IsCompact (K : Set Gpts))
  {J : Type uJ} [Fintype J]
  (e : unitaryUnramifiedCharacters (normCharacters χ) ≃ₜ* (J → Circle))
  (he : HasLaurentUnitaryCoordinates (normCharacters χ) e.toMulEquiv)
  (d : LeviNormalization χ A) (P Q : ParabolicPresentation χ K)

local notation "Par" => ParabolicPresentation χ K
set_option hygiene false in
local notation "V[" P "]" => compactFiber χ K (P).cocharacter (P).centralizer_eq A

include he in
private theorem pairValue_preserves_finiteSmoothFamilies
    (T : UnitaryComparisonFamily χ A P.cocharacter P.centralizer_eq
      Q.cocharacter Q.centralizer_eq)
    (hT : IsActualNormalizedComparison χ hG A d.center d.central d.quotientMeasure
      d.squareIntegrable d.irreducible K hK P Q T)
    {R : (J → Circle) → V[P]} (hR : R ∈ finiteSmoothFamilies J V[P]) :
    (fun z => pairValue χ hG A K hK P Q T (e.symm z) (R z)) ∈ finiteSmoothFamilies J V[Q] := by
  obtain ⟨p, q, -, -, -, hreg, -, -, -⟩ := hT
  refine locallyRegularOperator_mem_finiteSmoothFamilies e.toMulEquiv he
    ((continuous_unitaryParameter χ).comp e.symm.continuous)
    (fun z => pairValue χ hG A K hK P Q T (e.symm z)) (fun z => ?_) hR
  obtain ⟨U, N, b, hzU, ⟨hU, hN, hb, -⟩, hval⟩ := hreg (e.symm z)
  exact ⟨U, N, b, hU, hzU, hN, hb, fun w hw => hval (e.symm w) hw⟩

include he in
/-- The regular common-Levi comparison and its reverse preserve finite smooth
families in the fixed compact pictures. -/
theorem pairValue_finiteSmoothFamilies_iff
    (T : UnitaryComparisonFamily χ A P.cocharacter P.centralizer_eq
      Q.cocharacter Q.centralizer_eq)
    (hT : IsActualNormalizedComparison χ hG A d.center d.central d.quotientMeasure
      d.squareIntegrable d.irreducible K hK P Q T)
    (R : (J → Circle) → V[P]) :
    (fun z => pairValue χ hG A K hK P Q T (e.symm z) (R z)) ∈ finiteSmoothFamilies J V[Q] ↔
      R ∈ finiteSmoothFamilies J V[P] := by
  refine ⟨?_, pairValue_preserves_finiteSmoothFamilies χ hG A K hK e he d P Q T hT⟩
  intro hR
  obtain ⟨⟨S, hS, hid, hcomp, -⟩, hind⟩ := closedCommonLeviCoherence χ hG A
    d.center d.central d.quotientMeasure d.squareIntegrable d.irreducible K hK d.splitCenter
  have hEq := hind P Q T (S P Q) hT (hS P Q)
  subst T
  have hback := pairValue_preserves_finiteSmoothFamilies χ hG A K hK e he d Q P
    (S Q P) (hS Q P) hR
  have hleft (z : J → Circle) :
      pairValue χ hG A K hK Q P (S Q P) (e.symm z)
        (pairValue χ hG A K hK P Q (S P Q) (e.symm z) (R z)) = R z := by
    have hc := (pairValue_comp_eq_iff χ hG A K hK P Q P (S P Q) (S Q P) (S P P)
      (e.symm z)).mp (hcomp P Q P (e.symm z))
    rw [(pairValue_eq_id_iff χ hG A K hK P (S P P) (e.symm z)).mp (hid P (e.symm z))] at hc
    exact LinearMap.congr_fun hc (R z)
  rwa [funext hleft] at hback

end ActualCommonLeviCoherence

namespace ActualConjugateLeviCoherence

open ActualCommonLeviCoherence

private theorem chartValue_bijective
    {Z V W : Type*} {S M : Z → Type*}
    [∀ z, AddCommGroup (S z)] [∀ z, Module ℂ (S z)]
    [∀ z, AddCommGroup (M z)] [∀ z, Module ℂ (M z)]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (cS : ∀ z, S z ≃ₗ[ℂ] V) (cM : ∀ z, M z ≃ₗ[ℂ] W)
    (L : ∀ z, S z →ₗ[ℂ] M z) (z : Z) (hL : Function.Bijective (L z)) :
    Function.Bijective (chartValue cS cM L z) := by
  simpa only [chartValue, LinearMap.coe_comp, LinearEquiv.coe_coe] using
    (cM z).bijective.comp (hL.comp (cS z).symm.bijective)

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (K : OpenSubgroup Gpts) (hK : IsCompact (K : Set Gpts))
  (g : K) (P : ParabolicPresentation χ K)

set_option hygiene false in
local notation "gG" => (g : Gpts)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso gG).hom)
set_option hygiene false in
local notation "Ag" => conjugateRepresentation χ gG A
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ gG
set_option hygiene false in
local notation "hKK" => RationalDynamicSource.conjugateCompact_eq_self gG K g.property
set_option hygiene false in
local notation "Pg" => conjugatePresentation χ gG K K hKK P
set_option hygiene false in
local notation "L" => unitaryTranslation χ gG A K K hKK P hG hK hK
set_option hygiene false in
local notation "cS" => unitaryChart χ hG A K hK P
set_option hygiene false in
local notation "cM" => fun z => unitaryChart χg hG Ag K hK (Pg) (zg z)

private theorem compactTranslation_bijective (z : unitaryUnramifiedCharacters (normCharacters χ)) :
    Function.Bijective (chartValue cS cM (fun w => (L w).toLinearMap) z) := by
  apply chartValue_bijective
  rw [Representation.Equiv.coe_toLinearMap]
  exact EquivLike.bijective (L z)

private theorem compactTranslation_const
    (z z' : unitaryUnramifiedCharacters (normCharacters χ)) :
    chartValue cS cM (fun w => (L w).toLinearMap) z =
      chartValue cS cM (fun w => (L w).toLinearMap) z' := by
  with_reducible_and_instances
    exact unitaryTranslation_chartValue_const χ hG A K hK g P z z'

variable (d : LeviNormalization χ A) (dg : LeviNormalization χg Ag)
  (Q : ParabolicPresentation χg K)
  (T : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ gG A K K P Q)
  (hT : IsActualComparison χ hG A K hK g d dg P Q (by with_reducible_and_instances exact T))
  {J : Type uJ} [Fintype J]
  (e : unitaryUnramifiedCharacters (normCharacters χg) ≃ₜ* (J → Circle))
  (he : HasLaurentUnitaryCoordinates (normCharacters χg) e.toMulEquiv)
  (sourceParameter : (J → Circle) → unitaryUnramifiedCharacters (normCharacters χ))
  (hParameter : ∀ z, zg (sourceParameter z) = e.symm z)

set_option hygiene false in
local notation "cT" => fun z => unitaryChart χg hG Ag K hK Q (zg z)

set_option maxHeartbeats 1500000 in
private theorem ofCommonLevi_chartValue_apply
    (U : ActualCommonLeviV3.UnitaryComparisonFamily χg Ag
      (Pg).cocharacter (Pg).centralizer_eq Q.cocharacter Q.centralizer_eq)
    (z : unitaryUnramifiedCharacters (normCharacters χ))
    (x : compactFiber χ K P.cocharacter P.centralizer_eq A) :
    chartValue cS cT
        (fun w => (ofCommonLevi χ gG A K K hKK P hG hK hK Q U w).toLinearMap) z x =
      pairValue χg hG Ag K hK (Pg) Q U (zg z)
        (chartValue cS cM (fun w => (L w).toLinearMap) z x) := by
  simp only [ofCommonLevi, Representation.IntertwiningMap.comp_toLinearMap]
  have key := LinearMap.congr_fun
    (chartValue_comp cS cM cT (fun w => (L w).toLinearMap)
      (fun w => by with_reducible_and_instances exact (U (zg w)).toLinearMap) z) x
  delta pairValue
  unfold ActualCommonLeviV3.compactValue
  simp only [chartValue, LinearMap.comp_apply] at key ⊢
  with_reducible_and_instances exact key

set_option maxHeartbeats 1800000 in
include hT he hParameter in
/-- In any target Laurent coordinates and their corresponding source
parameters, the actual translated comparison preserves and reflects finite
smoothness in the two dynamic compact pictures. -/
theorem actualComparison_finiteSmoothFamilies_iff
    (R : (J → Circle) → compactFiber χ K P.cocharacter P.centralizer_eq A) :
    (fun z => chartValue cS cT (fun w => (T w).toLinearMap) (sourceParameter z) (R z)) ∈
        finiteSmoothFamilies J (compactFiber χg K Q.cocharacter Q.centralizer_eq Ag) ↔
      R ∈ finiteSmoothFamilies J (compactFiber χ K P.cocharacter P.centralizer_eq A) := by
  let hEx := hT.2.2
  let U := hEx.choose
  have hU := hEx.choose_spec.1
  have hTU := hEx.choose_spec.2.1
  have hEq : T = ofCommonLevi χ gG A K K hKK P hG hK hK Q
      (by with_reducible_and_instances exact U) := by
    with_reducible_and_instances exact eq_of_heq hTU
  let B := LinearEquiv.ofBijective (chartValue cS cM (fun w => (L w).toLinearMap) 1)
    (compactTranslation_bijective χ hG A K hK g P 1)
  have hfactor :
      (fun z => chartValue cS cT (fun w => (T w).toLinearMap) (sourceParameter z) (R z)) =
      fun z => pairValue χg hG Ag K hK (Pg) Q U (e.symm z) (B (R z)) := by
    rw [hEq]
    funext z
    have hcomp := ofCommonLevi_chartValue_apply χ hG A K hK g P Q U (sourceParameter z) (R z)
    have hval := congrArg (pairValue χg hG Ag K hK (Pg) Q U) (hParameter z)
    have htr : chartValue cS cM (fun w => (L w).toLinearMap) (sourceParameter z) (R z) =
        B (R z) := LinearMap.congr_fun
          (compactTranslation_const χ hG A K hK g P (sourceParameter z) 1) (R z)
    exact hcomp.trans (congrArg₂ (fun (a : _ →ₗ[ℂ] _) b => a b) hval htr)
  rw [hfactor]
  exact (pairValue_finiteSmoothFamilies_iff χg hG Ag K hK e he dg (Pg) Q U hU
    (fun z => B (R z))).trans (mem_finiteSmoothFamilies_linearEquiv_iff R B)

end ActualConjugateLeviCoherence

end Langlands.Plancherel
