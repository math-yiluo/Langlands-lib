import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularConstants

/-! # The regular-point weak expansion on a set of twists -/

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
/-- **Proposition V.1.1 at the regular orbit points of a set `Q`.**
`UnweightedRegularPointIdentityStatement` restricted to the regular unitary twists `χ` that
satisfy `Q`: the premise `Q χ` follows `χ ∈ regularUnitaryTwists i ν I π.obj`. -/
def UnweightedRegularPointIdentityOnStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  letI : Fintype (WeylIndex i ν (rootSet i ν I) (rootSet i ν I')) :=
    @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I) (rootSet i ν I') hG hi)
  (∃ α : SimpleRoot i ν, α ∉ I') →
  IsSpecialVertexCompact ν hi K →
  LiftsInCompact I I' (K := K) R →
  SourceCompactNormalization hG hi hν I I' hζ (K := K) π hRefl hCST PG R PM →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj, Q χ →
  ∀ (C : ∀ s, CExtensionAt hG hi hν I I' hζ hζ' (nₛ s) (hnₛ s) K hKc hRefl hCST hPK π (PM s) χ)
    (q : rationalInducedSmoothOrbitSections hG hi hν I hKc hPK π) (m : RationalPoint F 𝐋.X),
    rationalOrbitWeakConstantTerm hG hi hν I hKc hPK π CM hCM mu hsq I' hA q (orbitMap χ)
        (leviRationalPointHomeomorph i ν I' m) =
      ∑ s, lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
        ((C s).value (sectionCompactPicture hG hi hν I hKc hPK π q χ)) m

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- **The pure-tensor comparison at the regular points of a set `Q`.**
`UnweightedRegularPureTensorIdentityStatement` restricted to the regular unitary twists `χ`
that satisfy `Q`. -/
def UnweightedRegularPureTensorIdentityOnStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  letI : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  (∃ α : SimpleRoot i ν, α ∉ I') →
  IsSpecialVertexCompact ν hi K →
  LiftsInCompact I I' (K := K) R →
  SourceCompactNormalization hG hi hν I I' hζ (K := K) π hRefl hCST PG R PM →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj, Q χ →
  ∀ (C : Extensions χ) {K₀ : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K₀ B)
    (hmem : ∀ L ∈ B, StandardParabolicBasisMember i ν (rootSet i ν I') qA L)
    (hρ : (induced χ).IsAdmissible),
    let D := standardCasselmanPairingData hG hi hν hζ' hB hA hmem
    ∀ (b : Coinvariants (smoothContragredient (induced χ).representation) D.N →ₗ[ℂ]
        Coinvariants (induced χ).representation D.Nbar →ₗ[ℂ] ℂ),
      D.IsStablePairing (induced χ).representation (induced χ).isSmooth b →
      ∀ (v : induced χ) (ℓ : SmoothDual (induced χ).representation) (m : RationalPoint F 𝐋.X),
        weakCasselmanTensorValue hG hi hν I I' hζ' π hA hB hmem χ hρ b m (v ⊗ₜ[ℂ] ℓ) =
          ∑ s, lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
            ((C s).value ((compactTensor χ).symm (v ⊗ₜ[ℂ] ℓ))) m

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- **The weak Jacquet decompositions at the regular points of a set `Q`.**
`WeakJacquetRegularDecompositionStatement` restricted to the regular unitary twists `χ` that
satisfy `Q`. -/
def WeakJacquetRegularDecompositionOnStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  letI : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  (∃ α : SimpleRoot i ν, α ∉ I') →
  IsSpecialVertexCompact ν hi K →
  LiftsInCompact I I' (K := K) R →
  SourceCompactNormalization hG hi hν I I' hζ (K := K) π hRefl hCST PG R PM →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj, Q χ →
  ∀ (C : Extensions χ) {K₀ : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K₀ B)
    (hmem : ∀ L ∈ B, StandardParabolicBasisMember i ν (rootSet i ν I') qA L)
    (hρ : (induced χ).IsAdmissible),
    let D := standardCasselmanPairingData hG hi hν hζ' hB hA hmem
    letI : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
    let hadm := standardCasselmanPairingData_normalizedActions_isAdmissible
      hG hi hν hζ' hB hA hmem (induced χ) hρ
    let j : rationalPoints A.toGrp →* D.M := standardComponentHom hA
    have hj (a : rationalPoints A.toGrp) : j a ∈ Subgroup.center D.M :=
      Subgroup.mem_center_iff.mpr fun m => (standardComponentHom_commute hA a m).symm
    ∃ (W : Indices → Type (max u uV)) (_ : ∀ s, AddCommGroup (W s)) (_ : ∀ s, Module ℂ (W s))
      (τ : ∀ s, Representation ℂ D.M (W s)),
      (∀ s, IsAdmissible (τ s)) ∧ (∀ s, (τ s).IsIrreducible) ∧
      (∀ s t, s ≠ t → IsEmpty ((τ s).Equiv (τ t))) ∧
      ∃ (e : (unitaryWeightPart j hj Jord).toRepresentation.Equiv (representation τ))
        (eDual : (unitaryWeightPart j hj Jopp).toRepresentation.Equiv
          (representation (fun s => smoothContragredient (τ s)))),
        ∀ (v : induced χ) (ℓ : SmoothDual (induced χ).representation) (m : RationalPoint F 𝐋.X)
          (s : Indices),
          (eDual (unitaryWeightProjection j hj Jopp hadm.2 (Jacquet.mk _ D.N ℓ)) s).val
              (τ s (leviRationalPointHomeomorph i ν I' m)
                (e (unitaryWeightProjection j hj Jord hadm.1
                  (Jacquet.mk (induced χ).representation D.Nbar v)) s)) =
            γG * lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
              ((C s).value ((compactTensor χ).symm (v ⊗ₜ[ℂ] ℓ))) m

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- **The constants of the weak expansion at the regular points of a set `Q`.**
`WeakExpansionRegularConstantsStatement` restricted to the regular unitary twists `χ` that
satisfy `Q`. -/
def WeakExpansionRegularConstantsOnStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  letI : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  (∃ α : SimpleRoot i ν, α ∉ I') →
  IsSpecialVertexCompact ν hi K →
  LiftsInCompact I I' (K := K) R →
  SourceCompactNormalization hG hi hν I I' hζ (K := K) π hRefl hCST PG R PM →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj, Q χ →
  ∀ (C : Extensions χ) {K₀ : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K₀ B)
    (hmem : ∀ L ∈ B, StandardParabolicBasisMember i ν (rootSet i ν I') qA L)
    (hρ : (induced χ).IsAdmissible),
    let D := standardCasselmanPairingData hG hi hν hζ' hB hA hmem
    ∀ (b : Coinvariants (smoothContragredient (induced χ).representation) D.N →ₗ[ℂ]
        Coinvariants (induced χ).representation D.Nbar →ₗ[ℂ] ℂ),
      D.IsStablePairing (induced χ).representation (induced χ).isSmooth b →
      ∀ c : Indices → ℂ,
        (∀ (v : induced χ) (ℓ : SmoothDual (induced χ).representation) (m : RationalPoint F 𝐋.X),
          weakCasselmanTensorValue hG hi hν I I' hζ' π hA hB hmem χ hρ b m (v ⊗ₜ[ℂ] ℓ) =
            ∑ s, c s * lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
              ((C s).value ((compactTensor χ).symm (v ⊗ₜ[ℂ] ℓ))) m) →
        ∀ s, c s = 1

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- The weak Jacquet decompositions at all regular points give them at the regular points of
`Q`. -/
theorem weakJacquetRegularDecompositionOn_of_statement [BorelSpace (𝐌 ⧸ CM)]
    (hDec : WeakJacquetRegularDecompositionStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM) :
    WeakJacquetRegularDecompositionOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q :=
  fun hsq hprop hspec hlift hN χ hχ _ => hDec hsq hprop hspec hlift hN χ hχ

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- The constants statement at all regular points gives it at the regular points of `Q`. -/
theorem weakExpansionRegularConstantsOn_of_statement [BorelSpace (𝐌 ⧸ CM)]
    (hConst : WeakExpansionRegularConstantsStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM) :
    WeakExpansionRegularConstantsOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q :=
  fun hsq hprop hspec hlift hN χ hχ _ => hConst hsq hprop hspec hlift hN χ hχ

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 4000000 in
/-- The weak Jacquet decompositions and the computation of the constants at the regular points
of `Q` give the pure-tensor comparison there: Schur's lemma supplies constants `c_s`, the
decompositions turn the components into `γ(G|M')` times the lower coefficients, and the
constants `c_s γ(G|M')` are `1`. -/
theorem unweightedRegularPureTensorIdentityOn_of_steps [BorelSpace (𝐌 ⧸ CM)]
    (hDec : WeakJacquetRegularDecompositionOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q)
    (hConst : WeakExpansionRegularConstantsOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM Q) :
    UnweightedRegularPureTensorIdentityOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl
      hCST PG hA R PM Q := by
  intro hsq hprop hspec hlift hN χ hχ hQ C K₀ B hB hmem hρ D b hb v ℓ m
  let : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  obtain ⟨W, _, _, τ, hτ, hirr, hne, e, eDual, hcoef⟩ :=
    hDec hsq hprop hspec hlift hN χ hχ hQ C hB hmem hρ
  let : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
  have hadm := standardCasselmanPairingData_normalizedActions_isAdmissible
    hG hi hν hζ' hB hA hmem (induced χ) hρ
  have hcof : ∀ L : OpenSubgroup D.M, ∃ L' : OpenSubgroup D.M,
      IsCompact (L' : Set D.M) ∧ L' ≤ L := by
    let := (isClosed_standardLeviPoints i ν (rootSet i ν I')).locallyCompactSpace
    exact openSubgroupContainsCompactOpen D.M
  have hAd := standardCasselmanPairingData_admits hG hi hν hζ' hB hA hmem
    (induced χ).representation hρ
  let j : rationalPoints A.toGrp →* D.M := standardComponentHom hA
  have hj (a : rationalPoints A.toGrp) : j a ∈ Subgroup.center D.M :=
    Subgroup.mem_center_iff.mpr fun m => (standardComponentHom_commute hA a m).symm
  obtain ⟨c, hc⟩ := StablePairingData.weakJacquetPairingDiagonal D (induced χ).representation
    (standardRadicalModulus i ν (rootSet i ν I')) j hj τ hcof hτ hirr
    hne hadm.1 hadm.2 (induced χ).isSmooth hAd b hb e eDual
  have key1 : ∀ (v : induced χ) (ℓ : SmoothDual (induced χ).representation)
      (m : RationalPoint F 𝐋.X),
      weakCasselmanTensorValue hG hi hν I I' hζ' π hA hB hmem χ hρ b m (v ⊗ₜ[ℂ] ℓ) =
        D.unitaryCoefficientTensorConstantTerm (ρ := (induced χ).representation)
          (standardRadicalModulus i ν (rootSet i ν I')) j hj hadm.1 hadm.2
          b (v ⊗ₜ[ℂ] ℓ) (leviRationalPointHomeomorph i ν I' m) := fun v ℓ m => rfl
  have key2 : ∀ (v : induced χ) (ℓ : SmoothDual (induced χ).representation)
      (m : RationalPoint F 𝐋.X) (s : Indices),
      (eDual (unitaryWeightProjection j hj Jopp hadm.2
          (Jacquet.mk _ D.N ℓ)) s).val
        (τ s (leviRationalPointHomeomorph i ν I' m)
          (e (unitaryWeightProjection j hj Jord hadm.1
            (Jacquet.mk (induced χ).representation D.Nbar v)) s)) =
        γG * lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ
          ((C s).value ((compactTensor χ).symm (v ⊗ₜ[ℂ] ℓ))) m := hcoef
  have key : ∀ (v : induced χ) (ℓ : SmoothDual (induced χ).representation)
      (m : RationalPoint F 𝐋.X),
      weakCasselmanTensorValue hG hi hν I I' hζ' π hA hB hmem χ hρ b m (v ⊗ₜ[ℂ] ℓ) =
        ∑ s, (c s * γG) * lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π
          (PM s) χ ((C s).value ((compactTensor χ).symm (v ⊗ₜ[ℂ] ℓ))) m := fun v ℓ m =>
    (key1 v ℓ m).trans ((hc v ℓ _).trans (Finset.sum_congr rfl fun s _ =>
      (congrArg (c s * ·) (key2 v ℓ m s)).trans (mul_assoc (c s) γG _).symm))
  have h1 : ∀ s, c s * γG = 1 :=
    hConst hsq hprop hspec hlift hN χ hχ hQ C hB hmem hρ b hb (fun s => c s * γG) key
  exact (key v ℓ m).trans (Finset.sum_congr rfl fun s _ =>
    (congrArg (· * _) (h1 s)).trans (one_mul _))

set_option maxHeartbeats 4000000 in
/-- Apply the pure tensor comparison at the regular points of `Q` to the compact picture of an
orbit section. -/
theorem unweightedRegularPointIdentityOn_of_pureTensors
    (hTensor : UnweightedRegularPureTensorIdentityOnStatement hG hi hν I I' hζ hζ' hKc hPK
      sc hs π mu hRefl hCST PG hA R PM Q) :
    UnweightedRegularPointIdentityOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
      hRefl hCST PG hA R PM Q := by
  intro hprop hspec hlift hN χ hχ hQ C q m
  let : Fintype Indices := @Fintype.ofFinite _ (finite_weylIndex i ν (rootSet i ν I)
    (rootSet i ν I') hG hi)
  obtain ⟨K₀, B, hB, hmem⟩ := exists_standard_basis_for_component hG hi hν
    (rootSet_subset i ν I') hA
  let D := standardCasselmanPairingData hG hi hν hζ' hB hA hmem
  have hρ : (induced χ).IsAdmissible :=
    CompactInduction.induced_isAdmissible decomp closedU K hKc
      (exists_standardParabolicPoints_rootSet_mul hG hi hν I hPK) (twistRep χ).val.obj
      (continuous_projection_standard hG hi hν (rootSet_subset i ν I) decomp)
      (twistRep χ).val.property.2
  obtain ⟨b, hb⟩ := D.exists_isStablePairing
    (standardCasselmanPairingData_admits hG hi hν hζ' hB hA hmem (induced χ).representation hρ)
  let expand : CoefficientTensor (induced χ) →ₗ[ℂ] ℂ := ∑ s : Indices,
    (LocallyConstant.evalₗ ℂ m) ∘ₗ
      (lowerCompactCoefficient hG hi hν I I' hζ (nₛ s) (hnₛ s) hRefl hCST π (PM s) χ) ∘ₗ
      (C s).value ∘ₗ (compactTensor χ).symm.toLinearMap
  have heq : weakCasselmanTensorValue hG hi hν I I' hζ' π hA hB hmem χ hρ b m = expand := by
    apply TensorProduct.ext'
    intro v ℓ
    simpa only [expand, LinearMap.sum_apply, LinearMap.comp_apply, LocallyConstant.evalₗ_apply,
      LinearEquiv.coe_coe] using hTensor hsq hprop hspec hlift hN χ hχ hQ C hB hmem hρ b hb v ℓ m
  let φ := sectionCompactPicture hG hi hν I hKc hPK π q χ
  let t := rationalOrbitCoefficientTensor hG hi hν I hKc hPK π q χ
  have ht : (compactTensor χ).symm t = φ := by
    apply (compactTensor χ).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (rationalCompactCoefficientTensorEquiv_section hG hi hν I hKc hPK π q χ).symm
  calc
    _ = weakCasselmanTensorValue hG hi hν I I' hζ' π hA hB hmem χ hρ b m t :=
      congrFun (rationalOrbitWeakCasselman hG hi hν I hKc hPK π CM hCM mu hsq
        I' hζ' hB hA hmem χ q b hb) (leviRationalPointHomeomorph i ν I' m)
    _ = expand t := DFunLike.congr_fun heq t
    _ = _ := by
      simp only [expand, LinearMap.sum_apply, LinearMap.comp_apply, LocallyConstant.evalₗ_apply,
        LinearEquiv.coe_coe, ht]
      rfl

end Statements

end Langlands.HarishChandraSchwartz.WeakExpansion
