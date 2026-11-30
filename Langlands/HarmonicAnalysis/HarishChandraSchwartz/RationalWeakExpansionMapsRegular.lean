import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionMapsForward
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueVectorForm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerInducedLevi

/-! # The forward component maps of the weak constant term at a regular unitary twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor Langlands.Jacquet

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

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
  cFamilyAmbientAffine cFamilyLeviAffineHom cFamilyLeviAffine cFamilyLeviFiniteType

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))

set_option hygiene false in
local notation "α₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "ψ(" a ")" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i a (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁(" a ")" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ(a))
set_option hygiene false in
local notation "Pair₊" => ContinuedPair ψ(ζ') hG K hK θs
  (centralizer_auxiliary hG hi hν I I' hζ n hn ζ' α₊).symm f₀ ψ(ζ') rfl f₁(ζ')
  (conjugateRep hG hi hν I I' hζ n hn ζ' α₊ π.obj)
set_option hygiene false in
local notation "par₊" =>
  rationalUnramifiedParameterHomeomorph (factorParameterIso hG hi hν I I' hζ n hn ζ' α₊).symm
set_option hygiene false in
local notation "x(" z ")" => (Φ).symm (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ => (normalizedInductionFunctor dM uM).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "Bπ(" y ")" => π.obj.twist (Φ (y)).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ (y)))
set_option hygiene false in
local notation "Jord(" z ")" => normalizedActionOfModulus (induced z).representation
  (standardUnipotentPoints i ν (rootSet i ν I')) (standardLeviPoints i ν (rootSet i ν I'))
  (standardLeviPoints_le_normalizer_standardUnipotentPoints i ν (rootSet i ν I'))
  (standardRadicalModulus i ν (rootSet i ν I'))

set_option maxHeartbeats 4000000 in
/-- **The forward component map at a unitary twist** (Waldspurger V.1.1, proof, assertion (1)).
For a unitary unramified character `z` of `M(F)` and a continued pair `p₊` of the positive
factor that is regular at the auxiliary parameter of `x = Φ⁻¹ z`: the intertwiner of
representations of `M'(F)` from the ordinary normalized Jacquet module of the induced
representation `I_P^G(π ⊗ z)` along `U'(F)` to the lower induced representation
`I^{M'}_{M'∩s·P}(s(π ⊗ z))` on `M'(F)`, given by `continuedForwardJacquetMap` with the vector
transports `vectorSourceEquiv` and `vectorLowerEquiv`. -/
def regularForwardJacquetMap (z : unitaryUnramifiedCharacters νM) (ppos : Pair₊)
    (hppos : par₊ x(z) ∈ ppos.regularRegion) :
    Representation.IntertwiningMap Jord(z)
      (lowerInducedLeviRepresentation hG hi hν I I' hζ n hn π z) :=
  continuedForwardJacquetMap hG hi hν I I' hζ n hn ζ' α₊ hζ' K hK hPK π.obj ppos x(z) hppos
    (induced z) (vectorSourceEquiv hG hi hν I π z)
    (vectorLowerEquiv hG hi hν I I' hζ n hn π z).toIntertwiningMap

set_option maxHeartbeats 4000000 in
/-- On the class of `v` along `U'(F)`, `regularForwardJacquetMap` is the lower transport of the
descended map of the positive continued intertwiner at the source transport of `v`: the vector
`A₊(z, v)` of `cFactorContinued_vector_pos` and `cValueTensorCoefficient_vectorForm`. -/
theorem regularForwardJacquetMap_mk (z : unitaryUnramifiedCharacters νM) (ppos : Pair₊)
    (hppos : par₊ x(z) ∈ ppos.regularRegion) (v : induced z) :
    regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos
        (Jacquet.mk (induced z).representation (standardUnipotentPoints i ν (rootSet i ν I')) v) =
      vectorLowerEquiv hG hi hν I I' hζ n hn π z
        (cFactorOfMap hG hi hν I I' hζ n hn ζ' α₊ (Bπ(x(z)))
          (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos)
          (vectorSourceEquiv hG hi hν I π z v)) :=
  continuedForwardJacquetMap_mk hG hi hν I I' hζ n hn ζ' α₊ hζ' K hK hPK π.obj ppos x(z) hppos
    (induced z) (vectorSourceEquiv hG hi hν I π z)
    (vectorLowerEquiv hG hi hν I I' hζ n hn π z).toIntertwiningMap v

set_option maxHeartbeats 8000000 in
/-- **Nonvanishing of the forward component map** at every parameter of the regular region:
`π` is irreducible, so its carrier is nontrivial, and the lower transport is an equivalence. -/
theorem regularForwardJacquetMap_ne_zero (z : unitaryUnramifiedCharacters νM) (ppos : Pair₊)
    (hppos : par₊ x(z) ∈ ppos.regularRegion) :
    regularForwardJacquetMap hG hi hν I I' hζ n hn hζ' K hK hPK π z ppos hppos ≠ 0 :=
  haveI : Nontrivial π.obj :=
    Langlands.CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible π.obj.representation π.property.1
  continuedForwardJacquetMap_ne_zero hG hi hν I I' hζ n hn ζ' α₊ hζ' K hK hPK π.obj ppos x(z)
    hppos (induced z) (vectorSourceEquiv hG hi hν I π z)
    (vectorLowerEquiv hG hi hν I I' hζ n hn π z).toIntertwiningMap
    (vectorLowerEquiv hG hi hν I I' hζ n hn π z).injective

end Langlands.HarishChandraSchwartz.WeakExpansion
