import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SquareIntegrableSemisimplicity
import Langlands.Representation.Plancherel.DynamicCommonLeviPairCanonicalTransport
import Langlands.Representation.Plancherel.DynamicCommonLeviPairDual
import Langlands.Representation.Plancherel.DynamicOppositeSquareIntegrablePositivity
import Langlands.Representation.Plancherel.SquareIntegrableCentralPullback
import Langlands.Representation.Plancherel.ActualCommonLeviUnitaryContinuation
import Langlands.Representation.Plancherel.ActualOppositeFullDomainContinuationProof
import Langlands.Representation.Plancherel.ActualConjugateLeviCoherenceStatement
import Langlands.Representation.Unitary.CentralSubgroupForm

/-! # The canonical scalar against the dual round trip of a common-Levi pair -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

universe u uV uW

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

/-! ### The reciprocal value of a transported inverted fraction -/

namespace Langlands.Plancherel

section RoundTripValue

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom]
  (hH : GroupScheme.IsConnectedReductive H) (hG : GroupScheme.IsConnectedReductive G)

local instance roundTripPointTopologyG : TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X
local instance roundTripPointTopologyH : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

set_option hygiene false in
local notation "RH" => unramifiedRegularFunctions (fun ψ => (rationalNormCharacters H ψ).toMul)
set_option hygiene false in
local notation "RG" => unramifiedRegularFunctions (fun ψ => (rationalNormCharacters G ψ).toMul)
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

/-- Let `f = a / b` be a rational function on the unramified characters of `H` with `b`
nonzero at the trivial character, and transport `z ↦ f(z⁻¹)` along `e : H ≅ G`. If the
transport is nonzero and its reciprocal is regular on the unitary characters, the value of the
reciprocal at the trivial character times `a(1) / b(1)` is one. -/
theorem unitaryValue_inv_transport_inversion_mul (e : H ≅ G) {f : KH} {a b : RH}
    {x : unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul)}
    (hx : unitaryToUnramified H 1 = x) (hb : b.val x ≠ 0)
    (hf : f = algebraMap RH KH a / algebraMap RH KH b)
    (hne : Φ e (ιH f) ≠ 0)
    (hreg : RationalFunctionUnitaryRegular G hG (Φ e (ιH f))⁻¹) :
    rationalUnitaryValue G hG (Φ e (ιH f))⁻¹ hreg 1 * (a.val x / b.val x) = 1 := by
  subst hx
  let y := unitaryToUnramified G 1
  have hone : rationalUnramifiedCharacterRestrict e.hom y = unitaryToUnramified H 1 := by
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro _
    rfl
  have hinv : (unitaryToUnramified H 1)⁻¹ = unitaryToUnramified H 1 := by
    have h1 : unitaryToUnramified H 1 = 1 := Subtype.ext rfl
    rw [h1, inv_one]
  let σ := unramifiedRegularInversion (fun ψ => (rationalNormCharacters H ψ).toMul)
  let a' := rationalUnramifiedRegularFunctionsEquiv e (σ a)
  let b' := rationalUnramifiedRegularFunctionsEquiv e (σ b)
  have ha' : a'.val y = a.val (unitaryToUnramified H 1) := by
    change (σ a).val (rationalUnramifiedCharacterRestrict e.hom y) = _
    rw [hone, unramifiedRegularInversion_apply, hinv]
  have hb' : b'.val y = b.val (unitaryToUnramified H 1) := by
    change (σ b).val (rationalUnramifiedCharacterRestrict e.hom y) = _
    rw [hone, unramifiedRegularInversion_apply, hinv]
  have hf' : Φ e (ιH f) = algebraMap RG KG a' / algebraMap RG KG b' := by
    rw [hf, map_div₀, map_div₀, rationalUnramifiedFunctionFieldInversion_algebraMap,
      rationalUnramifiedFunctionFieldInversion_algebraMap,
      rationalUnramifiedFunctionFieldEquiv_algebraMap,
      rationalUnramifiedFunctionFieldEquiv_algebraMap]
  obtain ⟨m, n, hn, hmn⟩ := hreg 1
  rw [rationalUnitaryValue_eq G hG hreg 1 hn hmn, ← ha', ← hb']
  have hprod : (1 : KG) = algebraMap RG KG (a' * m) / algebraMap RG KG (b' * n) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, ← hf', ← hmn, mul_inv_cancel₀ hne]
  have hunit : (1 : KG) = algebraMap RG KG 1 / algebraMap RG KG 1 := by
    rw [map_one, div_one]
  have hbn : (b' * n).val y ≠ 0 := by
    change b'.val y * n.val y ≠ 0
    rw [hb']
    exact mul_ne_zero hb hn
  have h1 : (1 : RG).val y ≠ 0 := one_ne_zero
  have hval := rationalFunction_value_eq G (continuous_rationalValuationImageProjection G) hG
    hbn h1 hprod hunit
  change a'.val y * m.val y / (b'.val y * n.val y) = 1 / 1 at hval
  rw [div_one] at hval
  calc m.val y / n.val y * (a'.val y / b'.val y)
      = a'.val y * m.val y / (b'.val y * n.val y) := by ring
    _ = 1 := hval

/-- Let `s` be the transport along `e : H ≅ G` of `z ↦ f(z⁻¹)`, where `f` is the scalar
extracted from a composite `q ∘ p` of two continued operators on the unramified characters of
`H`. If `s` is nonzero and `s⁻¹` is regular on the unitary characters, the value of `s⁻¹` at
the trivial character times the coefficient of `q ∘ p` at the trivial character is one. -/
theorem unitaryValue_inv_transport_composite_mul (e : H ≅ G)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {Ω Λ : Set (unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul))}
    {A : Ω → V →ₗ[ℂ] W} {B : Λ → W →ₗ[ℂ] V}
    (p : UnramifiedOperatorFamily.RationalOperatorContinuationData Ω A)
    (q : UnramifiedOperatorFamily.RationalOperatorContinuationData Λ B)
    (hΩ : Ω.Nonempty) (hΛ : Λ.Nonempty) (v : V) (ℓ : V →ₗ[ℂ] ℂ) {s : KG}
    (hs : s = Φ e (ιH (continuedCompositeRationalScalar H
      (continuous_rationalValuationImageProjection H) hH p q hΩ hΛ v ℓ)))
    (hne : s ≠ 0) (hreg : RationalFunctionUnitaryRegular G hG s⁻¹)
    {w : unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul)}
    (hw : unitaryToUnramified H 1 = w) (hwp : w ∈ p.regularRegion) (hwq : w ∈ q.regularRegion) :
    rationalUnitaryValue G hG s⁻¹ hreg 1 * p.continuedCompositeScalar q v ℓ ⟨w, hwp, hwq⟩ =
      1 := by
  subst hs
  obtain ⟨a, b, _, hb, hf, hval⟩ := continuedCompositeRationalScalar_spec H
    (continuous_rationalValuationImageProjection H) hH p q hΩ hΛ v ℓ
  exact (congrArg (rationalUnitaryValue G hG _ hreg 1 * ·) (hval ⟨w, hwp, hwq⟩)).trans
    (unitaryValue_inv_transport_inversion_mul hH hG e hw (hb ⟨w, hwp, hwq⟩) hf hne hreg)

end RoundTripValue

end Langlands.Plancherel

/-! ### The canonical scalar times the dual round trip -/

namespace Langlands.Plancherel.DynamicCommonLeviPairRoundTripValue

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
local instance roundTripLeviMeasurable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (levi χ) := borel _
local instance roundTripLeviBorel (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (levi χ) := ⟨rfl⟩
local instance roundTripLeviLocallyCompact (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace
local instance roundTripLeviSecondCountable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))
/-- Borel structure on an actual dynamic radical. -/
local instance roundTripRadicalMeasurable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (radical ψ) := borel _
local instance roundTripRadicalBorel (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (radical ψ) := ⟨rfl⟩
local instance roundTripRadicalLocallyCompact (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (radical ψ) :=
  (radical_isClosed ψ).locallyCompactSpace
local instance roundTripRadicalSecondCountable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (radical ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set (RationalPoint F G.X))
/-- Borel structure on the intersection of two actual radicals. -/
local instance roundTripIntersectionMeasurable
    (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace ((radical ψ).subgroupOf (radical ψ')) := borel _
local instance roundTripIntersectionBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace ((radical ψ).subgroupOf (radical ψ')) := ⟨rfl⟩
/-- Borel structure on the quotient of an actual radical by an intersection. -/
local instance roundTripQuotientMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (QuotientSpace (U := radical ψ) (radical ψ')) := borel _
local instance roundTripQuotientBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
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

set_option maxHeartbeats 400000 in
/-- The canonical scalar of the pullback of an irreducible representation, square integrable
modulo a central subgroup, along a topological group isomorphism is nonzero. -/
theorem scalar_ne_zero_of_pullback {M : Type u} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] (e : levi ψ ≃ₜ* M) (A : SmoothRep.{0, u, uV} ℂ M)
    (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
    [MeasurableSpace (M ⧸ C)] [BorelSpace (M ⧸ C)]
    (mu : Measure (M ⧸ C)) [mu.IsHaarMeasure]
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation mu)
    (Ps : OppositeScalarData ψ hRefl hCST hG K hK hPK hOppK (SmoothRep.pullback e A)) :
    Ps.scalar ≠ 0 := by
  let : MeasurableSpace (levi ψ ⧸ C.comap e.toMonoidHom) := borel _
  have : BorelSpace (levi ψ ⧸ C.comap e.toMonoidHom) := ⟨rfl⟩
  exact (DynamicOppositeSquareIntegrablePositivity.unitaryPositive_of_squareIntegrable ψ hRefl
    hCST hG K hK hPK hOppK (SmoothRep.pullback e A) Ps.forward Ps.reverse
    Ps.forwardOpen Ps.forwardNonempty Ps.forwardContained Ps.reverseOpen Ps.reverseNonempty
    Ps.reverseContained Ps.irreducibleOpen Ps.irreducibleNonempty Ps.irreducible
    (C.comap e.toMonoidHom) (centralSubgroup_comap_le_center e C hC)
    (centralSubgroupPullbackMeasure e C mu)
    (isSquareIntegrableModCentralSubgroup_pullback e C mu hC A.representation hsq)).1

set_option maxHeartbeats 400000 in
include D in
/-- The canonical scalar of `X`, transported to `ψ`, is nonzero. -/
theorem scalar_ne_zero
    (Ps : OppositeScalarData ψ hRefl hCST hG K hK hPK hOppK (changeRepresentation χ ψ hψ X)) :
    Ps.scalar ≠ 0 :=
  scalar_ne_zero_of_pullback ψ hRefl hCST hG K hK hPK hOppK (leviChange χ ψ hψ).symm X
    D.center D.central D.quotientMeasure D.squareIntegrable Ps

include hpar hrad hδ hKsplit hK'split in
/-- The canonical scalar of `X` for `ψ` is the transport to `ψ` of `z ↦ f(z⁻¹)`, where `f` is
the scalar extracted from the dual round trip `p₁ ∘ p₂` (first `p₂` from `P(ψ)` to `P(ψ')`, then
`p₁` back) on the smooth contragredient by a compact vector `φ'` of the `P(ψ)` picture and the
functional `c • ⟨φ, ·⟩`, provided `c ⟨φ, φ'⟩ = 1` and `X` carries an invariant positive form. -/
theorem scalar_eq_transport_inversion
    (Ps : OppositeScalarData ψ hRefl hCST hG K hK hPK hOppK (changeRepresentation χ ψ hψ X))
    (hadm : X.IsAdmissible) (b : InvariantPositiveForm X.representation)
    (pF : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' X)
      (compactFamily χ hG K hK ψ hψ hPK ψ' hψ' hψ'K hδ X))
    (pR : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ X)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hPK hδ' X))
    {Dm Em : Set (unramifiedCharacters (normCharacters χ))}
    (hD : IsOpen Dm) (hneD : Dm.Nonempty) (hDΩ : Dm ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' X)
    (hE : IsOpen Em) (hneE : Em.Nonempty) (hEΛ : Em ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ X)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ X.contragredient)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hPK hδ' X.contragredient))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' X.contragredient)
      (compactFamily χ hG K hK ψ hψ hPK ψ' hψ' hψ'K hδ X.contragredient))
    (hΛ' : (pairFullDomainRegion χ K hK ψ' hψ' ψ X.contragredient).Nonempty)
    (hΩ' : (pairFullDomainRegion χ K hK ψ hψ ψ' X.contragredient).Nonempty)
    (φ : CompactInductionPicture (commonDecomposition χ ψ hψ) K X) (φ' : Picture) (c : ℂ)
    (hc : (c • (Bil).flip φ') φ = 1) :
    Ps.scalar = rationalUnramifiedFunctionFieldEquiv hpχ hLχ (parameterProjection_continuous ψ)
      hLψ (parameterChangeIso χ ψ hψ) (rationalUnramifiedFunctionFieldInversion Lχ hpχ hLχ
        (continuedCompositeRationalScalar Lχ hpχ hLχ p₂ p₁ hΩ' hΛ' φ' (c • Bil φ))) := by
  have hbot : radical ψ ⊓ radical ψ' = ⊥ := by
    rw [hrad]
    exact radical_inf_oppositeRadical _
  have hrec := fun m => DynamicCommonLeviPairDual.pairHaarReciprocity χ hRefl hCST hG ψ hψ ψ'
    hψ' hrad m
  have hdual := DynamicCommonLeviPairDual.continuedCompositeRationalScalar_pair_contragredient
    χ hG K hK ψ hψ hPK ψ' hψ' hψ'K hbot hrec hδ hδ' hKsplit hK'split X hadm b pF pR p₂ p₁
    hD hneD hDΩ hE hneE hEΛ hΩ' hΛ' φ φ' c
  have hGT :=
    DynamicCommonLeviPairCanonicalTransport.conditionalCanonicalRationalScalar_change_eq_pairComposite
      χ ψ ψ' hRefl hCST hG hψ hψ' hpar hrad K hK hPK hOppK hψ'K hδ hδ' X pF pR
      hneD hDΩ hneE hEΛ Ps.forward Ps.reverse
      Ps.forwardOpen Ps.forwardNonempty Ps.forwardContained Ps.reverseOpen Ps.reverseNonempty
      Ps.reverseContained Ps.irreducibleOpen Ps.irreducibleNonempty Ps.irreducible φ
      (c • (Bil).flip φ') hc
  have hX := (rationalUnramifiedFunctionFieldInversion_involutive Lχ hpχ hLχ _).symm.trans
    (congrArg (rationalUnramifiedFunctionFieldInversion Lχ hpχ hLχ) hdual.symm)
  exact hGT.trans (congrArg (rationalUnramifiedFunctionFieldEquiv hpχ hLχ
    (parameterProjection_continuous ψ) hLψ (parameterChangeIso χ ψ hψ)) hX)

include hpar hrad hδ hKsplit hK'split D in
/-- **The canonical scalar against the dual round trip** (Waldspurger VI.4.1(ii), p. 313).
Let `ψ` and `ψ'` be cocharacters with the centralizer of `χ` and opposite parabolics, let `K`
be a compact open subgroup in Iwasawa position for both and stable under both Levi
projections, and let `X` be an irreducible representation of the common Levi, square
integrable modulo a split central subgroup. For canonical scalar data `Ps` of `X` for `ψ`
and continuations `p₂` of the compact integral from `P(ψ)` to `P(ψ')` and `p₁` back on the
smooth contragredient, regular at the trivial character, there are a compact vector `u` of the
`P(ψ)` picture and a functional `ℓ` with `ℓ u = 1` such that the value at the trivial character
of the reciprocal canonical scalar times the coefficient `ℓ (p₁(1) (p₂(1) u))` of the round trip
`P(ψ) → P(ψ') → P(ψ)` is one. -/
theorem unitaryValue_mul_roundTrip
    (Ps : OppositeScalarData ψ hRefl hCST hG K hK hPK hOppK (changeRepresentation χ ψ hψ X))
    (hreg : RationalFunctionUnitaryRegular Lψ hLψ Ps.scalar⁻¹)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ X.contragredient)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hPK hδ' X.contragredient))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' X.contragredient)
      (compactFamily χ hG K hK ψ hψ hPK ψ' hψ' hψ'K hδ X.contragredient))
    (hΛ' : (pairFullDomainRegion χ K hK ψ' hψ' ψ X.contragredient).Nonempty)
    (hΩ' : (pairFullDomainRegion χ K hK ψ hψ ψ' X.contragredient).Nonempty)
    {w : unramifiedCharacters (normCharacters χ)} (hw : w = 1)
    (h₁ : w ∈ p₁.regularRegion) (h₂ : w ∈ p₂.regularRegion) :
    ∃ (u : Picture) (ℓ : Picture →ₗ[ℂ] ℂ), ℓ u = 1 ∧
      rationalUnitaryValue Lψ hLψ Ps.scalar⁻¹ hreg 1 *
        p₂.continuedCompositeScalar p₁ u ℓ ⟨w, h₂, h₁⟩ = 1 := by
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
  refine ⟨φ', c • Bil φ, hℓ, ?_⟩
  have hone : unitaryToUnramified Lχ 1 = w := by
    subst hw
    exact Subtype.ext rfl
  have hscalar := scalar_eq_transport_inversion (χ := χ) (ψ := ψ) (ψ' := ψ') (hRefl := hRefl)
    (hCST := hCST) (hG := hG) (hψ := hψ) (hψ' := hψ') (hpar := hpar) (hrad := hrad) (K := K)
    (hK := hK) (hPK := hPK) (hOppK := hOppK) (hψ'K := hψ'K) (hδ := hδ) (hδ' := hδ')
    (hKsplit := hKsplit) (hK'split := hK'split) (X := X) (Ps := Ps) (hadm := hadm) (b := b)
    (pF := pF) (pR := pR) (hD := sF.isOpen_region) (hneD := sF.nonempty_region)
    (hDΩ := sF.converges) (hE := sR.isOpen_region) (hneE := sR.nonempty_region)
    (hEΛ := sR.converges) (p₁ := p₁) (p₂ := p₂) (hΛ' := hΛ') (hΩ' := hΩ') (φ := φ) (φ' := φ')
    (c := c) (hc := hc)
  have hne := scalar_ne_zero (χ := χ) (ψ := ψ) (hRefl := hRefl) (hCST := hCST) (hG := hG)
    (hψ := hψ) (K := K) (hK := hK) (hPK := hPK) (hOppK := hOppK) (X := X) (D := D) (Ps := Ps)
  exact unitaryValue_inv_transport_composite_mul hLχ hLψ (parameterChangeIso χ ψ hψ) p₂ p₁ hΩ' hΛ'
    φ' (c • Bil φ) hscalar hne hreg hone h₂ h₁

end Langlands.Plancherel.DynamicCommonLeviPairRoundTripValue
