import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction
import Langlands.Representation.Plancherel.ActualOppositeCompactScalar
import Langlands.Representation.Plancherel.ActualCommonLeviV3ScalarProduct

/-! # The reciprocal scalar for the opposite weak coefficient -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.ActualCommonLeviV3

open Aubert.General Induction UnramifiedOperatorFamily
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviRationalTensor

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : ∀ g : rationalPoints G, ∃ p : parabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK : ∀ g : rationalPoints G, ∃ p : oppositeParabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))

set_option hygiene false in
local notation "χop" => Dynamic.inverseCocharacter χ
set_option hygiene false in
local notation "he" => Dynamic.centralizer_inverseCocharacter χ
set_option hygiene false in
local notation "M" => parameterScheme χ
set_option hygiene false in
local notation "hM" => parameterScheme_isConnectedReductive χ hG
set_option hygiene false in
local notation "R" => unramifiedRegularFunctions (normCharacters χ)
set_option hygiene false in
local notation "L" => rationalUnramifiedFunctionField M (parameterProjection_continuous χ) hM

variable (p : ContinuedPair χ hG K hK χ rfl hPK χop he hOppK A)
  (q : ContinuedPair χ hG K hK χop he hOppK χ rfl hPK A.contragredient)
  (a : ScalarInverseData χ hG K hK χ rfl hPK χop he hOppK A p q)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (P : OppositeScalarData χ hRefl hCST hG K hK hPK hOppK A.contragredient)

set_option hygiene false in
local notation "D" => genericLocus χ hG K hK χ rfl hPK χop he hOppK A p q
set_option hygiene false in
local notation "J" => a.forwardDual.presentation.continuedOperator

set_option maxHeartbeats 4200000 in
/-- The reciprocal scalar in the normalized tensor of an opposite pair
is the inverse of the canonical smooth-dual scalar at the inverse unitary
parameter. The two forward continuations agree there. -/
theorem oppositeInverseScalar_eq_canonical [Nontrivial A.contragredient]
    (hreg : RationalFunctionUnitaryRegular M hM P.scalar⁻¹)
    (z : unitaryUnramifiedCharacters (normCharacters χ)) (hz : unitaryParameter χ z ∈ D)
    (hF : (unitaryParameter χ z)⁻¹ ∈ P.forward.regularRegion)
    (hR : (unitaryParameter χ z)⁻¹ ∈ P.reverse.regularRegion) :
    (a.scalarDenominator.val (unitaryParameter χ z) /
      a.scalarNumerator.val (unitaryParameter χ z)) =
        rationalUnitaryValue M hM P.scalar⁻¹ hreg z⁻¹ ∧
      J ⟨(unitaryParameter χ z)⁻¹,
        a.forward_regular ⟨unitaryParameter χ z, hz⟩⟩ =
        P.forward.continuedOperator ⟨(unitaryParameter χ z)⁻¹, hF⟩ := by
  let w : D := ⟨unitaryParameter χ z, hz⟩
  let x := w.val⁻¹
  let h := a.forward_regular w
  have hforward := oppositeForwardContinuedPair_eq χ K hK hRefl hCST hG A.contragredient
    hPK hOppK P.forward a.forwardDual ⟨x, h, hF⟩
  have hreverse := oppositeReverseContinuedPair_eq χ K hK hRefl hCST hG A.contragredient
    hPK hOppK P.reverse q ⟨x, w.property.choose.2, hR⟩
  obtain ⟨n, d, _, _, hscalar, hs⟩ := conditionalCanonicalRationalScalar_compact_spec
    χ K hK hRefl hCST hG A.contragredient hPK hOppK P.forward P.reverse
    P.forwardOpen P.forwardNonempty P.forwardContained P.reverseOpen P.reverseNonempty
    P.reverseContained P.irreducibleOpen P.irreducibleNonempty P.irreducible
  have hcomp :
      (a.scalarNumerator.val w.val / a.scalarDenominator.val w.val) •
        (LinearMap.id : Module.End ℂ (CompactInductionPicture (decomposition χ) K A.contragredient)) =
      (n.val x / d.val x) • LinearMap.id :=
    (a.reverse_forward w).symm.trans
      ((congrArg₂ LinearMap.comp hreverse hforward).trans (hs ⟨x, hF, hR⟩))
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp
    (continuedPair_continuedOperator_ne_zero χ hG K hK χ rfl hPK χop he hOppK A.contragredient
      a.forwardDual ⟨x, h⟩)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (LinearMap.map_zero _)
  have hquot : a.scalarNumerator.val w.val / a.scalarDenominator.val w.val = n.val x / d.val x := by
    apply smul_left_injective ℂ hv0
    have hv' := LinearMap.congr_fun hcomp v
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using hv'
  have hn : n.val x ≠ 0 := by
    have hne := div_ne_zero (a.numerator_nonzero w) (a.denominator_nonzero w)
    rw [hquot] at hne
    exact (div_ne_zero_iff.mp hne).1
  have hinv : P.scalar⁻¹ = algebraMap R L d / algebraMap R L n := by
    change (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A.contragredient
      P.forward P.reverse P.forwardNonempty P.forwardContained P.reverseNonempty
        P.reverseContained P.irreducibleNonempty P.irreducible)⁻¹ = _
    rw [hscalar, inv_div]
  have hx : unitaryToUnramified M z⁻¹ = x := map_inv (unitaryParameter χ) z
  have hvalue := rationalUnitaryValue_eq M hM hreg z⁻¹ (hx.symm ▸ hn) hinv
  refine ⟨?_, hforward⟩
  calc
    _ = (a.scalarNumerator.val w.val / a.scalarDenominator.val w.val)⁻¹ := (inv_div _ _).symm
    _ = (n.val x / d.val x)⁻¹ := congrArg Inv.inv hquot
    _ = _ := by rw [inv_div, hvalue, hx]

end Langlands.Plancherel.ActualCommonLeviV3
