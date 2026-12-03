import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularTestVectors
import Langlands.Representation.Jacquet.StandardAverageTestFunctional

/-! # Test vectors for the regular-point weak expansion from dual-identity data -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily Langlands.Jacquet
open Langlands.Aubert.FiniteProduct (representation)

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
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I

variable {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'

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
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)

set_option hygiene false in
local notation "nₛ" => R.normalizer
set_option hygiene false in
local notation "hnₛ" => R.levi_le
set_option hygiene false in
local notation "decomp" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "closedU" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ =>
  (normalizedInductionFunctor decomp closedU).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "compactTensor" χ => rationalCompactCoefficientTensorEquiv hG hi hν I hKc hPK π χ
set_option hygiene false in
local notation "Indices" => WeylIndex i ν (rootSet i ν I) (rootSet i ν I')
set_option hygiene false in
local notation "Extensions" χ => ∀ s : Indices,
  CExtensionAt hG hi hν I I' hζ hζ' (nₛ s) (hnₛ s) K hKc hRefl hCST hPK π (PM s) χ
set_option hygiene false in
local notation "Jord" => normalizedActionOfModulus (induced χ).representation D.Nbar D.M D.hMNbar
  (standardRadicalModulus i ν (rootSet i ν I'))
set_option hygiene false in
local notation "Jopp" => D.oppositeNormalizedAction (induced χ).representation
  (standardRadicalModulus i ν (rootSet i ν I'))
set_option hygiene false in
local notation "γG" => ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i)
  K hKc : ℝ) : ℂ)

section Statements

variable (Q : unitaryUnramifiedCharacters νM → Prop)

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- **Dual-identity data for the terms of the weak expansion at the regular points of a set
`Q`.** In the setting of `WeakExpansionRegularConstantsStatement`, at a regular unitary twist `χ`
satisfying `Q`, for every compact-open normal basis `B` of standard parabolic basis members and
every Weyl index `s`: the lower coefficients `L_s(v ⊗ ℓ)(m')` (the lower coefficient of the value of
`C s` at `(compactTensor χ).symm (v ⊗ ℓ)`) satisfy `AverageTestDualIdentity` along
`leviRationalPointHomeomorph i ν I'`. That is, some admissible smooth representation `σ` of
`M'(F)`, on which the split component of `M'` acts by a unitary character, and some linear map
`E` from the induced representation to `σ` with `E(ρ(m u) x) = δ^{1/2}(m) σ(m) E(x)` on `P'(F)`
satisfy: `L_s(v ⊗ ℓ) = 0` when `E(v) = 0`, and some set `S` of smooth linear forms on `σ`,
separating the vectors of `σ` up to translation, has for every `w ∈ S` some `K₁ ∈ B` with
`K₁ ∩ M'(F)` fixing `w` and in the kernel of the half-modulus, and
`L_s(v ⊗ ℓ_w)(x) = w(σ(φ x) E(v))` for all `v` and lower points `x`, where
`φ = leviRationalPointHomeomorph i ν I'` and `ℓ_w` is `w ∘ E ∘ e_{K₁}`. -/
def WeakExpansionRegularTestVectorDataOnStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  (∃ α : SimpleRoot i ν, α ∉ I') →
  IsSpecialVertexCompact ν hi K →
  LiftsInCompact I I' (K := K) R →
  SourceCompactNormalization hG hi hν I I' hζ (K := K) π hRefl hCST PG R PM →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj, Q χ →
  ∀ (C : Extensions χ) {K₀ : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K₀ B),
    (∀ L ∈ B, StandardParabolicBasisMember i ν (rootSet i ν I') qA L) →
    (induced χ).IsAdmissible →
    ∀ s : Indices,
      AverageTestDualIdentity hB hA (induced χ).representation (induced χ).isSmooth
        (fun m : RationalPoint F 𝐋.X => leviRationalPointHomeomorph i ν I' m)
        (fun v ℓ m => lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
          ((C s).value ((compactTensor χ).symm (v ⊗ₜ[ℂ] ℓ))) m)

end Statements

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 8000000 in
/-- **Test vectors from dual-identity data.** For every predicate `Q`, the dual-identity data of
`WeakExpansionRegularTestVectorDataOnStatement` at `Q` give the test vectors of
`WeakExpansionRegularTestVectorOnStatement` at `Q`. -/
theorem weakExpansionRegularTestVectorOn_of_data [BorelSpace (𝐌 ⧸ CM)]
    (Q : unitaryUnramifiedCharacters νM → Prop)
    (hData : WeakExpansionRegularTestVectorDataOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q) :
    WeakExpansionRegularTestVectorOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST
      PG hA R PM Q := by
  intro hsq hprop hspec hlift hN χ hχ hQ C K₀ B hB hmem hρ D b hb s hne
  let : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
  have hadm := standardCasselmanPairingData_normalizedActions_isAdmissible
    hG hi hν hζ' hB hA hmem (induced χ) hρ
  have hj (a : rationalPoints A.toGrp) : standardComponentHom hA a ∈ Subgroup.center D.M :=
    Subgroup.mem_center_iff.mpr fun m => (standardComponentHom_commute hA a m).symm
  exact exists_averageTestFunctional_of_averageTestDualIdentity hG hi hν hζ' hB hA hmem
    (induced χ).representation (induced χ).isSmooth hj hadm.1 hadm.2 hρ hb _
    (x₀ := (leviRationalPointHomeomorph i ν I').symm 1) (ContinuousMulEquiv.apply_symm_apply _ _)
    (hData hsq hprop hspec hlift hN χ hχ hQ C hB hmem hρ s) hne

end Langlands.HarishChandraSchwartz.WeakExpansion
