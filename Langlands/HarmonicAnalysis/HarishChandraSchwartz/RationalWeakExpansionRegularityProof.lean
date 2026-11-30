import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularityAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionJointDomainProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeightedCContinuationPolesProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionUnitaryBoundProof

/-! # Regularity of the weighted c-family on the unitary orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact
open scoped CategoryTheory.MonObj

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open RationalPointFamily

universe u uV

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

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}

-- The binders below are those of `WeightedCRegularityBorelStatement` (section `Targets` of
-- `RationalWeakExpansionTargets`), in the same order; the Borel instance is bound last, as there.
variable {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)

omit [BorelSpace (𝐌 ⧸ CM)] in
set_option linter.overlappingInstances false in
set_option maxHeartbeats 1000000 in
/-- The weighted c-family has an extension regular at every unitary twist. -/
theorem weightedCRegularityBorel [BorelSpace (𝐌 ⧸ CM)] :
    WeightedCRegularityBorelStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST PG R
      PM := by
  exact weightedCRegularityFromInputs hG hi hν I I' hζ hζ' K hKc hRefl hCST hPK π PG
    sc hs mu R PM
    (fun s => cDomainInteriorNonempty hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s)
      hKc sc hs π mu)
    (fun s hN => weightedCContinuationPoles hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s)
      K hKc hRefl hCST hPK π PG (PM s) hN sc hs mu)
    (fun s hN => weightedCUnitaryBound hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s)
      K hKc hRefl hCST hPK π PG (PM s) hN sc hs mu)

end Langlands.HarishChandraSchwartz.WeakExpansion
