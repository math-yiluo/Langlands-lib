import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction
import Langlands.Representation.Plancherel.DenseOpenUnitaryParameters
import Langlands.Representation.Plancherel.ActualCommonLeviCoherenceReduction
import Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissibleProof
import Langlands.Representation.Plancherel.PlancherelWeightSymmetry

/-! # Transport of the scalar weight at unitary characters -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel

section Values

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType J.X.hom]
  (hH : IsConnectedReductive H) (hJ : IsConnectedReductive J)

local instance sourceValueTopology : TopologicalSpace (rationalPoints H) :=
  rationalPointTopology F H.X
local instance targetValueTopology : TopologicalSpace (rationalPoints J) :=
  rationalPointTopology F J.X

set_option hygiene false in
local notation "Φ" e => rationalUnramifiedFunctionFieldEquiv
  (continuous_rationalValuationImageProjection H) hH
  (continuous_rationalValuationImageProjection J) hJ e

/-- Evaluating the transported rational function at the transported unitary
character gives the original value. -/
theorem rationalUnitaryValue_functionFieldEquiv_apply (e : H ≅ J)
    {f : rationalUnramifiedFunctionField H (continuous_rationalValuationImageProjection H) hH}
    (hf : RationalFunctionUnitaryRegular H hH f)
    (z : unitaryUnramifiedCharacters (fun a => (rationalNormCharacters H a).toMul)) :
    rationalUnitaryValue J hJ ((Φ e) f) (hf.functionFieldEquiv hH hJ e)
      (rationalUnitaryCharacterIso e z) = rationalUnitaryValue H hH f hf z := by
  have hχ : rationalUnramifiedCharacterRestrict e.hom
      (unitaryToUnramified J (rationalUnitaryCharacterIso e z)) = unitaryToUnramified H z := by
    change unitaryToUnramified H ((rationalUnitaryCharacterIso e).symm
      (rationalUnitaryCharacterIso e z)) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  obtain ⟨m, n, hn, hfmn⟩ := hf z
  have hn' : (rationalUnramifiedRegularFunctionsEquiv e n).val
      (unitaryToUnramified J (rationalUnitaryCharacterIso e z)) ≠ 0 := by
    rwa [rationalUnramifiedRegularFunctionsEquiv_apply, rationalUnramifiedRegularFunctionsMap_apply,
      hχ]
  rw [rationalUnitaryValue_eq H hH hf z hn hfmn,
    rationalUnitaryValue_eq J hJ _ _ hn'
      (by rw [hfmn, map_div₀, rationalUnramifiedFunctionFieldEquiv_algebraMap,
        rationalUnramifiedFunctionFieldEquiv_algebraMap]),
    rationalUnramifiedRegularFunctionsEquiv_apply, rationalUnramifiedRegularFunctionsMap_apply,
    rationalUnramifiedRegularFunctionsEquiv_apply, rationalUnramifiedRegularFunctionsMap_apply, hχ]

end Values

namespace OppositeScalarData

open Aubert.General DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : ∀ g : rationalPoints G, ∃ p : parabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK : ∀ g : rationalPoints G, ∃ p : oppositeParabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (P : OppositeScalarData χ hRefl hCST hG K hK hPK hOppK A)

variable {χ hG hRefl hCST K hK hPK hOppK A}

set_option hygiene false in
local notation "M" => parameterScheme χ
set_option hygiene false in
local notation "hM" => parameterScheme_isConnectedReductive χ hG
set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)

set_option maxHeartbeats 2600000 in
/-- Equivalent inducing objects give the same canonical scalar for the same
opposite pair and compact normalization. -/
theorem scalar_eq_of_equiv {B : SmoothRep.{0, u, uV} ℂ (levi χ)}
    (e : A.representation.Equiv B.representation)
    (Q : OppositeScalarData χ hRefl hCST hG K hK hPK hOppK B) :
    Q.scalar = P.scalar := by
  let α := (parameterTransport χ (1 : unramifiedCharacters (normCharacters χ))).val.toMonoidHom
  have hα : α = 1 := by
    change (parameterTransport χ (1 : unramifiedCharacters (normCharacters χ))).val.toMonoidHom = 1
    rw [map_one]
    rfl
  have htw : twist α A.representation = A.representation :=
    (congrArg (fun w => twist w A.representation) hα).trans (twist_one A.representation)
  let E : (A.twist α (unramifiedCharacter_isOpen_ker (leviNormCharacters χ)
      (parameterTransport χ 1))).representation.Equiv B.representation :=
    (equivOfRepresentationEq htw).trans e
  simpa only [rationalUnramifiedFunctionFieldTranslation_one, RingEquiv.refl_apply] using
    DynamicOppositeScalarTwist.conditionalCanonicalRationalScalar_twist χ K hK 1 E
      hRefl hCST hG hPK hOppK P.forward P.reverse P.forwardNonempty P.forwardContained
      P.reverseNonempty P.reverseContained P.irreducibleOpen P.irreducibleNonempty P.irreducible
      Q.forward Q.reverse Q.forwardOpen Q.forwardNonempty Q.forwardContained
      Q.reverseOpen Q.reverseNonempty Q.reverseContained Q.irreducibleNonempty Q.irreducible

/-- The two continued operators are regular on a dense open set of
inverse unitary parameters. -/
theorem isOpen_dense_unitary_inverseRegularRegion :
    IsOpen {z : Xu | (ActualCommonLeviV3.unitaryParameter χ z)⁻¹ ∈
        P.forward.regularRegion ∩ P.reverse.regularRegion} ∧
    Dense {z : Xu | (ActualCommonLeviV3.unitaryParameter χ z)⁻¹ ∈
        P.forward.regularRegion ∩ P.reverse.regularRegion} := by
  have hF := UnramifiedOperatorFamily.isDenseOpenUnitaryRegion_nonzero M hM P.forward.denominator
    (P.forward.denominator_ne_zero (P.forwardNonempty.mono P.forwardContained))
  have hR := UnramifiedOperatorFamily.isDenseOpenUnitaryRegion_nonzero M hM P.reverse.denominator
    (P.reverse.denominator_ne_zero (P.reverseNonempty.mono P.reverseContained))
  have h := hF.inter M hR
  let e : Xu → Xu := Inv.inv
  have hpre :
      {z : Xu | (ActualCommonLeviV3.unitaryParameter χ z)⁻¹ ∈
        P.forward.regularRegion ∩ P.reverse.regularRegion} =
      e ⁻¹' (ActualCommonLeviV3.unitaryParameter χ ⁻¹'
        (P.forward.regularRegion ∩ P.reverse.regularRegion)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, e, map_inv]
  rw [hpre]
  exact ⟨(h.isOpen.preimage (ActualCommonLeviCoherence.continuous_unitaryParameter χ)).preimage
    continuous_inv, h.unitary_dense.preimage (isOpenMap_inv Xu)⟩

section ConjugateChange

variable (g : K) (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

set_option hygiene false in
local notation "χg" => (χ ≫ (G.innerIso (g : rationalPoints G)).hom)
set_option hygiene false in
local notation "Ag" => conjugateRepresentation χ (g : rationalPoints G) A

variable (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χg)
  (hs : StandardIntertwining.CommonLeviSplitting.IsCommonLeviSplitting K χg ψ)
  (hPKg : ∀ x : rationalPoints G, ∃ p : parabolic χg, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppKg : ∀ x : rationalPoints G, ∃ p : oppositeParabolic χg, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (hPK' : ∀ x : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK' : ∀ x : rationalPoints G, ∃ p : oppositeParabolic ψ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (Pg : OppositeScalarData χg hRefl hCST hG K hK hPKg hOppKg Ag)
  (P' : OppositeScalarData ψ hRefl hCST hG K hK hPK' hOppK'
    (changeRepresentation χg ψ hψ Ag))

set_option hygiene false in
local notation "Mg" => parameterScheme χg
set_option hygiene false in
local notation "hMg" => parameterScheme_isConnectedReductive χg hG
set_option hygiene false in
local notation "M'" => parameterScheme ψ
set_option hygiene false in
local notation "hM'" => parameterScheme_isConnectedReductive ψ hG
set_option hygiene false in
local notation "e" => parameterConjugationIso χ (g : rationalPoints G)
set_option hygiene false in
local notation "e'" => parameterChangeIso χg ψ hψ
set_option hygiene false in
local notation "Φg" => rationalUnramifiedFunctionFieldEquiv
  (parameterProjection_continuous χ) hM (parameterProjection_continuous χg) hMg e
set_option hygiene false in
local notation "Φ'" => rationalUnramifiedFunctionFieldEquiv
  (parameterProjection_continuous χg) hMg (parameterProjection_continuous ψ) hM' e'
set_option hygiene false in
local notation "θg" => rationalUnitaryCharacterIso e
set_option hygiene false in
local notation "θ'" => rationalUnitaryCharacterIso e'

include Pg hs in
set_option maxHeartbeats 4200000 in
/-- The reciprocal of the source scalar has the same value after compact
Weyl conjugation and a change to any parabolic with the transported Levi
for which the compact has the common-Levi splitting. -/
theorem reciprocalValue_conjugateChange
    (ha : (Ag).IsAdmissible) (hl : (Ag).HasFiniteLength)
    (hr : RationalFunctionUnitaryRegular M hM P.scalar⁻¹) :
    ∃ hr' : RationalFunctionUnitaryRegular M' hM' P'.scalar⁻¹,
      ∀ z : Xu,
        rationalUnitaryValue M' hM' P'.scalar⁻¹ hr' (θ' (θg z)) =
          rationalUnitaryValue M hM P.scalar⁻¹ hr z := by
  have := hG.smooth
  have hg : Pg.scalar = Φg P.scalar :=
    conditionalDynamicOppositeConjugationScalar_of_eq conditionalDynamicOppositeConjugationScalar
      χ hRefl hCST hG (g : rationalPoints G) K hK hPK hOppK A
      P.forward P.reverse P.forwardOpen P.forwardNonempty P.forwardContained
      P.reverseOpen P.reverseNonempty P.reverseContained P.irreducibleOpen
      P.irreducibleNonempty P.irreducible
      K (RationalDynamicSource.conjugateCompact_eq_self (g : rationalPoints G) K g.property)
      hK hPKg hOppKg Pg.forward Pg.reverse Pg.forwardOpen Pg.forwardNonempty Pg.forwardContained
      Pg.reverseOpen Pg.reverseNonempty Pg.reverseContained Pg.irreducibleOpen
      Pg.irreducibleNonempty Pg.irreducible
  have hψ' : P'.scalar = Φ' Pg.scalar :=
    conditionalDynamicCommonLeviScalarAdmissible χg ψ hRefl hCST hG hψ K hK hs
      hPKg hOppKg hPK' hOppK' Ag ha hl Pg.forward Pg.reverse
      Pg.forwardOpen Pg.forwardNonempty Pg.forwardContained
      Pg.reverseOpen Pg.reverseNonempty Pg.reverseContained Pg.irreducibleOpen
      Pg.irreducibleNonempty Pg.irreducible P'.forward P'.reverse
      P'.forwardOpen P'.forwardNonempty P'.forwardContained
      P'.reverseOpen P'.reverseNonempty P'.reverseContained P'.irreducibleOpen
      P'.irreducibleNonempty P'.irreducible
  have he : P'.scalar⁻¹ = Φ' (Φg P.scalar⁻¹) := by
    rw [hψ', hg, map_inv₀, map_inv₀]
  have hrg := hr.functionFieldEquiv hM hMg e
  have hrψ := hrg.functionFieldEquiv hMg hM' e'
  have hr' : RationalFunctionUnitaryRegular M' hM' P'.scalar⁻¹ := he.symm ▸ hrψ
  refine ⟨hr', fun z => ?_⟩
  rw [rationalUnitaryValue_congr M' hM' he hr' hrψ,
    rationalUnitaryValue_functionFieldEquiv_apply hMg hM' e' hrg,
    rationalUnitaryValue_functionFieldEquiv_apply hM hMg e hr]

end ConjugateChange

set_option maxHeartbeats 2800000 in
/-- The reciprocal scalar for the smooth contragredient at the inverse
unitary parameter has the value of the original reciprocal scalar. -/
theorem reciprocalValue_contragredient
    (hA : A.IsAdmissible) (b : InvariantPositiveForm A.representation)
    (hKsplit : ∀ p : parabolic χ, (p : rationalPoints G) ∈ K →
      ((decomposition χ).projection p : rationalPoints G) ∈ K)
    (hOppKsplit : ∀ p : oppositeParabolic χ, (p : rationalPoints G) ∈ K →
      ((oppositeDecomposition χ).projection p : rationalPoints G) ∈ K)
    (Pd : OppositeScalarData χ hRefl hCST hG K hK hPK hOppK A.contragredient)
    (hr : RationalFunctionUnitaryRegular M hM P.scalar⁻¹) :
    ∃ hd : RationalFunctionUnitaryRegular M hM Pd.scalar⁻¹,
      ∀ z : Xu, rationalUnitaryValue M hM Pd.scalar⁻¹ hd z⁻¹ =
        rationalUnitaryValue M hM P.scalar⁻¹ hr z := by
  let e := rationalUnramifiedFunctionFieldInversion M (parameterProjection_continuous χ) hM
  have he : Pd.scalar = e P.scalar :=
    DynamicOppositeContragredientDomain.conditionalCanonicalRationalScalar_contragredient
      χ K hK hRefl hCST hG hPK hOppK A hA b hKsplit hOppKsplit
      P.forward P.reverse P.forwardOpen P.forwardNonempty P.forwardContained
      P.reverseOpen P.reverseNonempty P.reverseContained P.irreducibleOpen
      P.irreducibleNonempty P.irreducible Pd.forward Pd.reverse
      Pd.forwardOpen Pd.forwardNonempty Pd.forwardContained
      Pd.reverseOpen Pd.reverseNonempty Pd.reverseContained Pd.irreducibleOpen
      Pd.irreducibleNonempty Pd.irreducible
  have hinv : Pd.scalar⁻¹ = e P.scalar⁻¹ := by rw [he, map_inv₀]
  have hri := hr.inversion M hM
  have hd : RationalFunctionUnitaryRegular M hM Pd.scalar⁻¹ := hinv.symm ▸ hri
  refine ⟨hd, fun z => ?_⟩
  rw [rationalUnitaryValue_congr M hM hinv hd hri,
    rationalUnitaryValue_inversion M hM hr, inv_inv]

end OppositeScalarData

end Langlands.Plancherel
