import Langlands.Representation.Plancherel.DynamicCommonLeviPairRoundTripValue
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction
import Langlands.Representation.Plancherel.PlancherelWeightSymmetry

/-! # The canonical scalar as an inverted dual round-trip fraction -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

universe u uV uW

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

/-! ### Regularity and value of an inverted transported fraction -/

namespace Langlands.Plancherel

section TransportInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom]
  (hH : GroupScheme.IsConnectedReductive H) (hG : GroupScheme.IsConnectedReductive G)

local instance roundFracPointTopologyG : TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X
local instance roundFracPointTopologyH : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

set_option hygiene false in
local notation "KH" =>
  rationalUnramifiedFunctionField H (continuous_rationalValuationImageProjection H) hH
set_option hygiene false in
local notation "KG" =>
  rationalUnramifiedFunctionField G (continuous_rationalValuationImageProjection G) hG
set_option hygiene false in
local notation "ιH" => rationalUnramifiedFunctionFieldInversion H
  (continuous_rationalValuationImageProjection H) hH
set_option hygiene false in
local notation "Φ" => rationalUnramifiedFunctionFieldEquiv
  (continuous_rationalValuationImageProjection H) hH
  (continuous_rationalValuationImageProjection G) hG

/-- Let `P = Φ e (ι S)` for an isomorphism `e : H ≅ G`. If `P` is nonzero and `P⁻¹` is regular
at every unitary character of `G`, then `S` is nonzero, `S⁻¹` is regular at every unitary
character of `H`, and the two inverses have the same value at the trivial character. -/
theorem inv_unitaryRegular_of_transport_inversion (e : H ≅ G) (S : KH) (P : KG)
    (hP : P = Φ e (ιH S)) (hP0 : P ≠ 0) (hreg : RationalFunctionUnitaryRegular G hG P⁻¹) :
    S ≠ 0 ∧ ∃ hS : RationalFunctionUnitaryRegular H hH S⁻¹,
      rationalUnitaryValue G hG P⁻¹ hreg 1 = rationalUnitaryValue H hH S⁻¹ hS 1 := by
  have hinv : P⁻¹ = Φ e (ιH S⁻¹) := by
    rw [hP, map_inv₀, map_inv₀]
  have hS0 : S ≠ 0 := by
    intro h0
    apply hP0
    rw [hP, h0, map_zero, map_zero]
  have hιreg : RationalFunctionUnitaryRegular H hH (ιH S⁻¹) := by
    intro y
    have h := hreg (rationalUnitaryUnramifiedCharacterRestrict e.inv y)
    rw [hinv] at h
    have ht : unitaryToUnramified G (rationalUnitaryUnramifiedCharacterRestrict e.inv y) =
        rationalUnramifiedCharacterTransport e (unitaryToUnramified H y) := Subtype.ext rfl
    rw [ht] at h
    exact (rationalFunctionRegularAt_equiv_iff (continuous_rationalValuationImageProjection H) hH
      (continuous_rationalValuationImageProjection G) hG e (ιH S⁻¹) _).mp h
  have hιι : ιH (ιH S⁻¹) = S⁻¹ := rationalUnramifiedFunctionFieldInversion_involutive H
    (continuous_rationalValuationImageProjection H) hH _
  have hS : RationalFunctionUnitaryRegular H hH S⁻¹ := by
    have h := hιreg.inversion H hH
    rw [hιι] at h
    exact h
  refine ⟨hS0, hS, ?_⟩
  have hΦreg : RationalFunctionUnitaryRegular G hG (Φ e (ιH S⁻¹)) := hinv ▸ hreg
  calc rationalUnitaryValue G hG P⁻¹ hreg 1
      = rationalUnitaryValue G hG (Φ e (ιH S⁻¹)) hΦreg 1 :=
        congrFun (rationalUnitaryValue_congr G hG hinv hreg hΦreg) 1
    _ = rationalUnitaryValue H hH (ιH S⁻¹) hιreg 1 :=
        rationalUnitaryValue_functionFieldEquiv_one hH hG e hιreg hΦreg
    _ = rationalUnitaryValue H hH (ιH (ιH S⁻¹)) (hιreg.inversion H hH) 1 := by
        rw [rationalUnitaryValue_inversion H hH hιreg 1, inv_one]
    _ = rationalUnitaryValue H hH S⁻¹ hS 1 :=
        congrFun (rationalUnitaryValue_congr H hH hιι _ hS) 1

end TransportInversion

end Langlands.Plancherel

/-! ### The canonical scalar times the dual round trip -/

namespace Langlands.Plancherel.DynamicCommonLeviPairRoundTripFraction

open DynamicCommonLeviPairRoundTripValue

open Aubert.General Induction UnramifiedOperatorFamily Haar StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviCompact
open ActualConjugateLeviCoherence (LeviNormalization)

open private pairFullDomain_continuation
  from Langlands.Representation.Plancherel.ActualOppositeFullDomainContinuationProof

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
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Borel structure on the literal Levi. -/
local instance roundFracLeviMeasurable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (levi χ) := borel _
local instance roundFracLeviBorel (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (levi χ) := ⟨rfl⟩
local instance roundFracLeviLocallyCompact (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace
local instance roundFracLeviSecondCountable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))
/-- Borel structure on an actual dynamic radical. -/
local instance roundFracRadicalMeasurable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (radical ψ) := borel _
local instance roundFracRadicalBorel (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (radical ψ) := ⟨rfl⟩
local instance roundFracRadicalLocallyCompact (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (radical ψ) :=
  (radical_isClosed ψ).locallyCompactSpace
local instance roundFracRadicalSecondCountable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (radical ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set (RationalPoint F G.X))
/-- Borel structure on the intersection of two actual radicals. -/
local instance roundFracIntersectionMeasurable
    (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace ((radical ψ).subgroupOf (radical ψ')) := borel _
local instance roundFracIntersectionBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace ((radical ψ).subgroupOf (radical ψ')) := ⟨rfl⟩
/-- Borel structure on the quotient of an actual radical by an intersection. -/
local instance roundFracQuotientMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (QuotientSpace (U := radical ψ) (radical ψ')) := borel _
local instance roundFracQuotientBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (QuotientSpace (U := radical ψ) (radical ψ')) := ⟨rfl⟩

variable (χ ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hpar : parabolic ψ' = oppositeParabolic ψ) (hrad : radical ψ' = oppositeRadical ψ)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (hPK : ∀ x : RationalPoint F G.X,
    ∃ p : parabolic ψ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hOppK : ∀ x : RationalPoint F G.X,
    ∃ p : oppositeParabolic ψ, ∃ k : K,
      x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hψ'K : ∀ x : RationalPoint F G.X,
    ∃ p : parabolic ψ', ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hδ : SquaredModulusCompatibility (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
  (hδ' : SquaredModulusCompatibility (commonDecomposition χ ψ' hψ') (radical_isClosed ψ')
    (commonDecomposition χ ψ hψ) (radical_isClosed ψ))
  (hKsplit : ∀ p : parabolic ψ, (p : RationalPoint F G.X) ∈ K →
    ((commonDecomposition χ ψ hψ).projection p : RationalPoint F G.X) ∈ K)
  (hK'split : ∀ p : parabolic ψ', (p : RationalPoint F G.X) ∈ K →
    ((commonDecomposition χ ψ' hψ').projection p : RationalPoint F G.X) ∈ K)
  (X : SmoothRep.{0, u, uV} ℂ (levi χ)) (D : LeviNormalization χ X)

set_option hygiene false in
local notation "Lχ" => parameterScheme χ
set_option hygiene false in
local notation "hpχ" => parameterProjection_continuous χ
set_option hygiene false in
local notation "hLχ" => parameterScheme_isConnectedReductive χ hG
set_option hygiene false in
local notation "Lψ" => parameterScheme ψ
set_option hygiene false in
local notation "hLψ" => parameterScheme_isConnectedReductive ψ hG
set_option hygiene false in
local notation "Picture" => CompactInductionPicture (commonDecomposition χ ψ hψ) K X.contragredient

set_option hygiene false in
local notation "Bil" => compactPictureDualBilin (commonDecomposition χ ψ hψ) K hK X

include hpar hrad hδ hKsplit hK'split D in
/-- **The canonical scalar as an inverted dual round-trip fraction** (Waldspurger VI.4.1(ii),
p. 313). In the situation of `DynamicCommonLeviPairRoundTripValue.unitaryValue_mul_roundTrip`,
for continuations `p₂` of the compact integral from `P(ψ)` to `P(ψ')` and `p₁` back on the
smooth contragredient, there is a normalized compact coefficient `(u, ℓ)` such that the
canonical scalar of `ψ` is nonzero and equals the transport to `ψ` of `z ↦ f(z⁻¹)`, where `f` is
the fraction extracted from the round trip `p₁ ∘ p₂` by `u` and `ℓ`. -/
theorem exists_scalar_eq_transport_inversion
    (Ps : OppositeScalarData ψ hRefl hCST hG K hK hPK hOppK (changeRepresentation χ ψ hψ X))
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ X.contragredient)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hPK hδ' X.contragredient))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' X.contragredient)
      (compactFamily χ hG K hK ψ hψ hPK ψ' hψ' hψ'K hδ X.contragredient))
    (hΛ' : (pairFullDomainRegion χ K hK ψ' hψ' ψ X.contragredient).Nonempty)
    (hΩ' : (pairFullDomainRegion χ K hK ψ hψ ψ' X.contragredient).Nonempty) :
    ∃ (u : Picture) (ℓ : Picture →ₗ[ℂ] ℂ), ℓ u = 1 ∧ Ps.scalar ≠ 0 ∧
      Ps.scalar = rationalUnramifiedFunctionFieldEquiv hpχ hLχ (parameterProjection_continuous ψ)
        hLψ (parameterChangeIso χ ψ hψ) (rationalUnramifiedFunctionFieldInversion Lχ hpχ hLχ
          (continuedCompositeRationalScalar Lχ hpχ hLχ p₂ p₁ hΩ' hΛ' u ℓ)) := by
  -- the representation is admissible, irreducible, unitarizable and of finite length
  have hcof := compactOpenCofinal_of_nonarchimedean (levi χ)
  have hadm : X.IsAdmissible := D.squareIntegrable.1
  have hirr : X.IsIrreducible := D.irreducible
  let : MeasurableSpace (levi χ ⧸ Subgroup.center (levi χ)) := borel _
  have : BorelSpace (levi χ ⧸ Subgroup.center (levi χ)) := ⟨rfl⟩
  let b : InvariantPositiveForm X.representation :=
    squareIntegrableCentralSubgroupForm D.center D.central hcof
      (DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one χ hG) D.irreducible
      D.quotientMeasure D.squareIntegrable
  have hunit := HarishChandraSchwartz.isUnitarizable_of_isSquareIntegrableModCentralSubgroup
    D.center D.central D.quotientMeasure hcof D.squareIntegrable
  have hfin := SmoothRep.hasFiniteLength_of_isIrreducible hirr
  obtain ⟨_, j, hj, _⟩ := D.splitCenter
  -- full-domain continuations of the pair on the representation
  let sF := ActualCommonLeviV3.continuedPairOfUnitarizable χ hG K hK ψ hψ hPK ψ' hψ' hψ'K
    X hadm hfin hunit
  let sR := ActualCommonLeviV3.continuedPairOfUnitarizable χ hG K hK ψ' hψ' hψ'K ψ hψ hPK
    X hadm hfin hunit
  obtain ⟨pF⟩ := pairFullDomain_continuation χ hG K hK ψ hψ hPK ψ' hψ' hψ'K X hj hadm hirr sF
  obtain ⟨pR⟩ := pairFullDomain_continuation χ hG K hK ψ' hψ' hψ'K ψ hψ hPK X hj hadm hirr sR
  -- a pair of compact vectors with nonzero pairing
  have hx : ∃ x : X, x ≠ 0 := by
    have := D.irreducible
    by_contra hn
    push Not at hn
    apply IsSimpleOrder.bot_ne_top (α := Subrepresentation X.representation)
    apply le_antisymm bot_le
    intro v _
    change v = 0
    exact hn v
  obtain ⟨x, hx⟩ := hx
  obtain ⟨φ, φ', hφ⟩ := exists_compactPictureDualPairing_ne_zero (commonDecomposition χ ψ hψ) K
    hK (radical_isClosed _) (parabolic_isClosed _) (commonProjection_continuous χ ψ hψ) hPK X x hx
  let c := (compactPictureDualPairing (commonDecomposition χ ψ hψ) K hK X φ φ')⁻¹
  have hc : (c • (Bil).flip φ') φ = 1 := inv_mul_cancel₀ hφ
  have hℓ : (c • Bil φ) φ' = 1 := inv_mul_cancel₀ hφ
  refine ⟨φ', c • Bil φ, hℓ, scalar_ne_zero (χ := χ) (ψ := ψ) (hRefl := hRefl) (hCST := hCST)
    (hG := hG) (hψ := hψ) (K := K) (hK := hK) (hPK := hPK) (hOppK := hOppK) (X := X) (D := D)
    (Ps := Ps), ?_⟩
  exact scalar_eq_transport_inversion (χ := χ) (ψ := ψ) (ψ' := ψ') (hRefl := hRefl)
    (hCST := hCST) (hG := hG) (hψ := hψ) (hψ' := hψ') (hpar := hpar) (hrad := hrad) (K := K)
    (hK := hK) (hPK := hPK) (hOppK := hOppK) (hψ'K := hψ'K) (hδ := hδ) (hδ' := hδ')
    (hKsplit := hKsplit) (hK'split := hK'split) (X := X) (Ps := Ps) (hadm := hadm) (b := b)
    (pF := pF) (pR := pR) (hD := sF.isOpen_region) (hneD := sF.nonempty_region)
    (hDΩ := sF.converges) (hE := sR.isOpen_region) (hneE := sR.nonempty_region)
    (hEΛ := sR.converges) (p₁ := p₁) (p₂ := p₂) (hΛ' := hΛ') (hΩ' := hΩ') (φ := φ) (φ' := φ')
    (c := c) (hc := hc)

end Langlands.Plancherel.DynamicCommonLeviPairRoundTripFraction
