import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularityAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCCompactFactorization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCUnitaryData
import Langlands.Representation.Plancherel.ActualCommonLeviV3SquareIntegrableData

/-! # The cleared unitary bound for the continued weighted c-family -/

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option hygiene false

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily ActualCommonLeviTensor
  DynamicCommonLeviPresentations ActualCommonLeviV3

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] factorCompactAmbientAffine factorCompactLeviAffineHom
  factorCompactLeviAffine factorCompactLeviFiniteType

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
  ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.leviMeasurable ActualCommonLeviV3.leviBorel

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

attribute [local instance] factorCompactPointTopology ActualCommonLeviV3.ambientMeasurable
  ActualCommonLeviV3.ambientBorel

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

local notation "M" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
local notation "m" => (n : rationalPoints G)
local notation "χG" => CommGroupScheme.groupHom ζ ≫ i
local notation "χ" => χG ≫ (G.innerIso m).hom
local notation "eG" => standardLeviDynamicHomeomorph hG hi hν I hζ

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M))
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)
  (hN : CommonCompactNormalization hG hi hν I I' hζ n hn K hRefl hCST π PG PM)
  {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ M₀) (hs : IsSplitComponent sc)

local notation "CM" => rationalLeviSplitCenter I sc
local notation "A" => conjugateRepresentation χG m (SmoothRep.pullback eG π.obj)
local notation "C" => weightedCTranslatedCenter hG hi hν I hζ n sc
local notation "Vertex" => GalleryVertex χ
local notation "θ" => (⟨χ, rfl⟩ : Vertex)
local notation "x" => weightedCAuxiliaryVertex hG hi hν I I' hζ n hn ζ'
  (outerCentralizer_pos hG hi hν I' hζ')
local notation "y" => weightedCAuxiliaryVertex hG hi hν I I' hζ n hn (-ζ')
  (outerCentralizer_neg hG hi hν I' hζ')

variable [(CM).Normal] [MeasurableSpace (M ⧸ CM)]
  (mu : Measure (M ⧸ CM)) [mu.IsHaarMeasure] [BorelSpace (M ⧸ CM)]

local notation "mq" => weightedCTranslatedMeasure hG hi hν I hζ n sc mu

set_option backward.isDefEq.respectTransparency.types false in
/-- Every rational continuation of the actual weighted c-family satisfies
the cleared unitary estimate in one fixed lower compact normed model. -/
theorem weightedCUnitaryBound :
    WeightedCUnitaryBoundStatement hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
      π PG PM hN sc hs mu := by
  intro hsq _ hne
  classical
  let hC := weightedCTranslatedCenter_le_center hG hi hν I hζ n sc hs
  let : (mq).IsInvInvariant := weightedCTranslatedMeasure_invInvariant hG hi hν I hζ n sc hs mu
  have hsq' := weightedCTranslated_isSquareIntegrable hG hi hν I hζ n π sc hs mu hsq
  have hsplit := weightedCTranslatedCenter_isActual hG hi hν I hζ n sc hs
  have hIr : (A).representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff π.obj.representation
      (weightedCLeviEquiv hG hi hν I hζ n)).mpr π.property.1
  let hcof := compactOpenCofinal_of_nonarchimedean (levi χ)
  let bForm := Classical.choice
    (isUnitarizable_of_isSquareIntegrableModCentralSubgroup C hC mq hcof hsq')
  let : (A).representation.IsIrreducible := hIr
  let : Nontrivial A := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (levi χ)) (A).representation.asModule
  let : (A).contragredient.representation.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof A hsq'.1).mpr hIr
  let : Nontrivial (A).contragredient :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (levi χ)) (A).contragredient.representation.asModule
  let iw (v : Vertex) :=
    factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK v.val)
  let p := compactContinuationSystemOfUnitary χ hG A K hK iw hsq'.1 hIr bForm
  let g₀ := genericComparisonDataOfSquareIntegrable χ hG A C hC mq K hK
    (y).val (y).property (iw y) (θ).val (θ).property (iw θ) hsq' hIr hsplit
  let g₁ := genericComparisonDataOfSquareIntegrable χ hG A C hC mq K hK
    (x).val (x).property (iw x) (y).val (y).property (iw y) hsq' hIr hsplit
  have hPG := standardLeviDensityCanonicalScalarNonzero hG hi hν I hζ sc hs mu π hRefl hCST PG hsq
  have hPM := lowerDensityCanonicalScalarNonzero hG hi hν I I' hζ n hn sc hs π mu hRefl hCST PM hsq
  have hs' := hs.comp_iso (weightedCParameterIso hG hi hν I hζ n).symm
  exact weightedC_hasClearedUnitaryBound_of_translatedData hG hi hν I I' hζ hζ' n hn K hK
    hRefl hCST hPK π PG PM hN iw p g₀ g₁ C hC mq hsq' hIr hsplit bForm hs' hPG hPM hne

end Langlands.HarishChandraSchwartz.WeakExpansion
