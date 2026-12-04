import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOppositeWeakScalarAlignment
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOppositeWeakScalarTransport
import Langlands.Representation.Plancherel.ActualCommonLeviV3Proof
import Langlands.Representation.Plancherel.ActualCommonLeviWeightedDualSlice

/-! # The finite smooth weighted coefficient family of an opposite branch -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uJ

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.ActualCommonLeviV3

open Aubert.General Induction UnramifiedOperatorFamily
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviRationalTensor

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
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact
  parabolicLocallyCompact radicalLocallyCompact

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
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)

variable (p : ContinuedPair χ hG K hK χ rfl hPK χop he hOppK A)
  (q : ContinuedPair χ hG K hK χop he hOppK χ rfl hPK A.contragredient)
  (a : ScalarInverseData χ hG K hK χ rfl hPK χop he hOppK A p q)
  (T : UnitaryComparisonFamily χ A χ rfl χop he)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (P : OppositeScalarData χ hRefl hCST hG K hK hPK hOppK A.contragredient)

set_option hygiene false in
local notation "D" => genericLocus χ hG K hK χ rfl hPK χop he hOppK A p q
set_option hygiene false in
local notation "V" => compactFiber χ K χ rfl A
set_option hygiene false in
local notation "ev" => compactPictureEvalOne (decomposition χ) K A
set_option hygiene false in
local notation "ev'" => compactPictureEvalOne (oppositeDecomposition χ) K A.contragredient

include a in
set_option maxHeartbeats 4200000 in
/-- Applying the ordinary identity evaluation and the inverse-scalar
weighted dual identity evaluation to a finite smooth compact tensor
family again gives a finite smooth coefficient family. -/
theorem exists_oppositeWeakBranchFamily [Nontrivial A] [Nontrivial A.contragredient]
    (hT : AgreesOnUnitaryGeneric χ hG A K hK χ rfl hPK χop he hOppK p q T)
    (hR : IsRegularUnitaryExtension χ hG A K hK χ rfl hPK χop he hOppK p q T)
    (hreg : RationalFunctionUnitaryRegular M hM P.scalar⁻¹)
    {J : Type uJ} [Fintype J] (κ : (J → Circle) → Xu) (hκ : Continuous κ)
    (hχ : ∀ g, IsSmoothFiniteTorusFunction (fun z =>
      unramifiedEvaluation (normCharacters χ) g (unitaryParameter χ (κ z))))
    (Y : (J → Circle) → V) (hY : Y ∈ finiteSmoothFamilies J V) :
    ∃ B : (J → Circle) → CoefficientTensor A,
      B ∈ finiteSmoothFamilies J (CoefficientTensor A) ∧
      ∀ (z : J → Circle) (_ : unitaryParameter χ (κ z) ∈ D)
        (hF : (unitaryParameter χ (κ z))⁻¹ ∈ P.forward.regularRegion)
        (_ : (unitaryParameter χ (κ z))⁻¹ ∈ P.reverse.regularRegion),
        B z = rationalUnitaryValue M hM P.scalar⁻¹ hreg (κ z)⁻¹ •
          TensorProduct.map ev ((ev').comp (P.forward.continuedOperator
            ⟨(unitaryParameter χ (κ z))⁻¹, hF⟩)) (Y z) := by
  obtain ⟨L, hL, hEval⟩ := exists_weightedDualIdentityEvaluation χ hG A K hK χ rfl hPK
    χop he hOppK T p q hT hR a κ hκ hχ
  refine ⟨fun z => TensorProduct.map ev (L z) (Y z),
    tensorMap_constLeft_apply_mem_finiteSmoothFamilies ev hL hY, ?_⟩
  intro z hz hF hRev
  obtain ⟨hs, hJ⟩ := oppositeInverseScalar_eq_canonical χ hG K hK hPK hOppK A p q a
    hRefl hCST P hreg (κ z) hz hF hRev
  have hLz : L z = rationalUnitaryValue M hM P.scalar⁻¹ hreg (κ z)⁻¹ •
      ((ev').comp (P.forward.continuedOperator ⟨(unitaryParameter χ (κ z))⁻¹, hF⟩)) := by
    apply LinearMap.ext
    intro w
    rw [hEval z hz, hs, hJ]
    rfl
  change TensorProduct.map ev (L z) (Y z) = _
  rw [hLz, TensorProduct.map_smul_right, LinearMap.smul_apply]

open ActualConjugateLeviCoherence (LeviNormalization)

attribute [local instance] LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

set_option maxHeartbeats 4800000 in
/-- For a normalized discrete series, the two identity evaluations with
the inverse scalar give a finite smooth family on the full compact torus.
The evaluation formula holds on a dense open set of unitary parameters. -/
theorem exists_weightedOppositeCompactEvaluation
    (L : LeviNormalization χ A)
    (hreg : RationalFunctionUnitaryRegular M hM P.scalar⁻¹)
    {J : Type uJ} [Fintype J] (κ : (J → Circle) → Xu) (hκ : Continuous κ)
    (hχ : ∀ g, IsSmoothFiniteTorusFunction (fun z =>
      unramifiedEvaluation (normCharacters χ) g (unitaryParameter χ (κ z))))
    (Y : (J → Circle) → V) (hY : Y ∈ finiteSmoothFamilies J V) :
    ∃ U : Set Xu, IsOpen U ∧ Dense U ∧
      ∃ B : (J → Circle) → CoefficientTensor A,
        B ∈ finiteSmoothFamilies J (CoefficientTensor A) ∧
        ∀ z, κ z ∈ U →
          ∃ hF : (unitaryParameter χ (κ z))⁻¹ ∈ P.forward.regularRegion,
            B z = rationalUnitaryValue M hM P.scalar⁻¹ hreg (κ z)⁻¹ •
              TensorProduct.map ev ((ev').comp (P.forward.continuedOperator
                ⟨(unitaryParameter χ (κ z))⁻¹, hF⟩)) (Y z) := by
  let : IsSimpleModule (MonoidAlgebra ℂ (levi χ)) A.representation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule A.representation).mp L.irreducible
  let : Nontrivial A := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (levi χ)) A.representation.asModule
  have hcof := compactOpenCofinal_of_nonarchimedean (levi χ)
  have hirr : A.contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof A L.squareIntegrable.1).mpr L.irreducible
  let : IsSimpleModule (MonoidAlgebra ℂ (levi χ)) A.contragredient.representation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule A.contragredient.representation).mp hirr
  let : Nontrivial A.contragredient := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (levi χ)) A.contragredient.representation.asModule
  obtain ⟨p₀, q₀, ⟨a₀⟩, hgen, -, T₀, hR, hT, -, -⟩ :=
    closedV31 χ hG A L.center L.central L.quotientMeasure L.squareIntegrable L.irreducible
      K hK χ rfl hPK χop he hOppK L.splitCenter
  obtain ⟨O, hO, _, hsub, _, hO'⟩ := hgen.2.2.2
  let U := (unitaryParameter χ) ⁻¹' O
  let U' := {z : Xu | (unitaryParameter χ z)⁻¹ ∈
    P.forward.regularRegion ∩ P.reverse.regularRegion}
  have hU : IsOpen U := hO.preimage (ActualCommonLeviCoherence.continuous_unitaryParameter χ)
  obtain ⟨hU'o, hU'd⟩ := P.isOpen_dense_unitary_inverseRegularRegion
  obtain ⟨B, hB, hformula⟩ :=
    exists_oppositeWeakBranchFamily χ hG K hK hPK hOppK A p₀ q₀ a₀ T₀ hRefl hCST P
      hT hR hreg κ hκ hχ Y hY
  refine ⟨U ∩ U', hU.inter hU'o, hO'.inter_of_isOpen_right hU'd hU'o, B, hB, ?_⟩
  intro z hz
  have hF : (unitaryParameter χ (κ z))⁻¹ ∈ P.forward.regularRegion := hz.2.1
  exact ⟨hF, hformula z (hsub hz.1) hF hz.2.2⟩

end Langlands.Plancherel.ActualCommonLeviV3
