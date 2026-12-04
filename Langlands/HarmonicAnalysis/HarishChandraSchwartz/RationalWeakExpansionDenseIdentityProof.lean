import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionDenseIdentityAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularTwistDensityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerCoefficientProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularPointIdentityProof

/-! # The weighted weak constant-term identity on a dense set of orbit points

`weightedWeakExpansionDenseIdentity` proves `WeightedWeakExpansionDenseIdentityStatement`, the
weighted form of Waldspurger's Proposition V.1.1 on a dense set of orbit points. It applies the
reduction `weightedWeakExpansionDenseIdentity_of_inputs` to its three inputs: density of the
regular unitary twists (`regularUnitaryTwistDense`), the lower orbit coefficients in the compact
pictures (`lowerCoefficientCompactPicture`), and the unweighted identity at regular orbit points
(`unweightedRegularPointIdentity`). -/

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

set_option maxHeartbeats 4000000 in
/-- **The weighted weak constant-term identity on a dense set of orbit points** (Waldspurger,
Proposition V.1.1, weighted as in the proof of Proposition VI.3.1). The reduction
`weightedWeakExpansionDenseIdentity_of_inputs` applied to `regularUnitaryTwistDense`,
`lowerCoefficientCompactPicture` and `unweightedRegularPointIdentity`. -/
theorem weightedWeakExpansionDenseIdentity :
    WeightedWeakExpansionDenseIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
      hRefl hCST PG hA R PM :=
  weightedWeakExpansionDenseIdentity_of_inputs hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
    hRefl hCST PG hA R PM (regularUnitaryTwistDense i ν I)
    (lowerCoefficientCompactPicture hG hi hν I I' hζ sc hs π mu hsq hRefl hCST R PM)
    (unweightedRegularPointIdentity hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST PG
      hA R PM)

end Langlands.HarishChandraSchwartz.WeakExpansion
