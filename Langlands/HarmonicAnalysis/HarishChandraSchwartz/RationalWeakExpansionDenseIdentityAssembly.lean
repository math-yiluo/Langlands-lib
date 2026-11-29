import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionGenericCExtension
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionUpperDensityNonzero
import Mathlib.Topology.Baire.Lemmas

/-! # The dense weighted identity from the unweighted identity at regular points -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open DynamicOppositeStandardIntertwining RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)

set_option hygiene false in
local notation "orbitMap" => discreteSeriesOrbitMap CM hCM mu νM
  (discreteSeriesClass CM hCM mu π hsq)
set_option hygiene false in
local notation "Wπ" => standardLeviPlancherelWeight hG hi hν I hζ π CM hCM mu hsq hRefl hCST
  PG.K PG.hK PG.hPK PG.hOppK PG.p PG.q PG.hDForward PG.hneForward PG.hDForwardΩ PG.hDReverse
  PG.hneReverse PG.hDReverseΩ PG.hD PG.hne PG.hirr PG.hreg
set_option hygiene false in
local notation "nₛ" => R.normalizer
set_option hygiene false in
local notation "hnₛ" => R.levi_le
set_option hygiene false in
local notation "χ_" s => lowerCocharacter i ν (rootSet i ν I') ζ (nₛ s)

set_option maxHeartbeats 4000000 in
/-- The weighted identity on a dense orbit locus follows from the regular unweighted formula,
regular twist density, and the lower compact coefficient comparison. -/
def WeightedWeakExpansionDenseReductionStatement : Prop :=
  RegularUnitaryTwistDenseStatement.{u, uV} i ν I →
  LowerCoefficientCompactPictureStatement hG hi hν I I' hζ sc hs π mu hsq hRefl hCST R PM →
  UnweightedRegularPointIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
    hsq hRefl hCST PG hA R PM →
  WeightedWeakExpansionDenseIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
    hRefl hCST PG hA R PM

set_option maxHeartbeats 4000000 in
/-- The supplied weighted continuations yield unweighted continuations on a dense common locus. -/
theorem weightedWeakExpansionDenseIdentity_of_inputs :
    WeightedWeakExpansionDenseReductionStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
      hRefl hCST PG hA R PM := by
  intro hTwists hLower hIdentity hprop hspec hlift hN q E Ψ hsec m
  let : Fintype (WeylIndex i ν (rootSet i ν I) (rootSet i ν I')) :=
    @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I) (rootSet i ν I') hG hi)
  let : Nontrivial π.obj := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule
      π.obj.representation).mp π.property.1
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ 𝐌) π.obj.representation.asModule
  obtain ⟨central, -⟩ := hsq.2
  have hRegular : Dense (regularUnitaryTwists i ν I π.obj) :=
    hTwists hG hi hν π.obj central.character central.acts
  have hμ := upperPackageDensity_ne_zero_of_squareIntegrable hG hi hν I hζ sc hs mu π hRefl
    hCST PG hsq
  choose Q hOpen hDense hExt using fun s =>
    exists_dense_cExtensionAt hG hi hν I I' hζ hζ' (nₛ s) (hnₛ s) K hKc hRefl hCST hPK π PG
      (PM s) (hN s) (E s) hμ
  have hAll : Dense (⋂ s, Q s) := by
    rw [← Set.sInter_range]
    refine (Set.finite_range Q).dense_sInter ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact hOpen s
    · rintro _ ⟨s, rfl⟩
      exact hDense s
  have hLocus := hRegular.inter_of_isOpen_right hAll (isOpen_iInter_of_finite hOpen)
  refine (dense_orbitMap_image I sc hs π mu hsq hLocus).mono ?_
  rintro _ ⟨χ, hχ, rfl⟩
  let C := fun s => Classical.choice (hExt s χ (Set.mem_iInter.mp hχ.2 s))
  have hUnweighted := hIdentity hprop hspec hlift hN χ hχ.1 C q m
  have hWeight := weightedCValueRelation hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST
    PG R PM
  have h : Wπ (orbitMap χ) * rationalOrbitWeakConstantTerm hG hi hν I hKc hPK π CM hCM mu hsq I'
        hA q (orbitMap χ) (leviRationalPointHomeomorph i ν I' m) =
      ∑ s, lowerPlancherelWeight hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π hsq hRefl hCST
          (PM s) (lowerOrbitMap hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π hsq (orbitMap χ)) *
        DynamicInducedOrbit.inducedOrbitCoefficientMap (H := 𝐋) hM' (χ_ s)
          (lowerK_isCompact hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s))
          (lowerPackage_iwasawa hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s))
          (lowerRepresentation hG hi hν I I' hζ (nₛ s) (hnₛ s) π)
          (lowerCentral hG hi hν I I' hζ (nₛ s) (hnₛ s) CM)
          (lowerCentral_le_center hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM)
          (lowerMeasure hG hi hν I I' hζ (nₛ s) (hnₛ s) CM mu)
          (lowerRepresentation_isSquareIntegrable hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π
            hsq) (Ψ s)
          (lowerOrbitMap hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π hsq (orbitMap χ)) m := by
    rw [hUnweighted, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hLower s (Ψ s) χ m, hsec s χ]
    have hValue := congrArg
      (fun L => lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
        (L (sectionCompactPicture hG hi hν I hKc hPK π q χ)) m)
      (hWeight hN s (E s) χ (C s))
    simp only [LinearMap.smul_apply, map_smul, LocallyConstant.smul_apply, smul_eq_mul] at hValue
    exact hValue.symm
  exact Set.mem_ofPred.mpr (by with_reducible exact h)

end Langlands.HarishChandraSchwartz.WeakExpansion
