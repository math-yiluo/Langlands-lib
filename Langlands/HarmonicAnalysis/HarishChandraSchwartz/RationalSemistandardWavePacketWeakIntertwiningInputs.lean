import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

/-! # Inputs of the intertwining expansion of the regularized weak integral -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison
open DynamicCommonLeviComposition
open private compactOperatorIdentityEval modulusParameter oppositeIndex oppositeLift
  oppositeParabolic comparedOppositeValue
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

section Integrand

open DynamicOppositeStandardIntertwining (normCharacters)
open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (coefficientFiber dualInductionEquiv tensorEquiv twistObject)

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P P' : ParabolicPresentation χ K)
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ P.cocharacter P.centralizer_eq)
    (DynamicOppositeStandardIntertwining.radical_isClosed P.cocharacter)
    (commonDecomposition χ P'.cocharacter P'.centralizer_eq)
    (DynamicOppositeStandardIntertwining.radical_isClosed P'.cocharacter))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))

/-- Evaluation at a point `x` of `G(F)` of the normalized induction, along the parabolic of
`P`, of the unramified twist of `A` by `z`. -/
def inducedEvalAt (z : unramifiedCharacters (normCharacters χ)) (x : rationalPoints G) :
    (DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition χ P.cocharacter P.centralizer_eq)
      (DynamicOppositeStandardIntertwining.radical_isClosed P.cocharacter)).obj
      (twistObject χ z A) →ₗ[ℂ] A where
  toFun f := eval _ _ f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dual factor of a Weyl summand: the functional-preserving comparison with induction of
the contragredient at `z⁻¹`, then the operator from the parabolic of `P` to that of `P'` at
`z⁻¹` selected by the regularized weak intertwining term, then evaluation at the identity. -/
def oppositeDualValue (z : unramifiedCharacters (normCharacters χ)) :
    (DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition χ P.cocharacter P.centralizer_eq)
      (DynamicOppositeStandardIntertwining.radical_isClosed P.cocharacter)).obj
      (twistObject χ z A).contragredient →ₗ[ℂ] A.contragredient :=
  (compactOperatorIdentityEval χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient z⁻¹ z⁻¹).comp
    (dualInductionEquiv χ hG P.cocharacter P.centralizer_eq A z).toLinearEquiv.toLinearMap

/-- **The integrand of one Weyl summand.** For a tensor `w` of the coefficient fiber at `z`,
a Levi point `m` and a point `x` of `G(F)`: the first factor of `w` is evaluated at `x`, the
second factor is sent to `oppositeDualValue`, and the coefficient of the resulting pure pair
is taken at `m`. -/
def oppositeIntegrand (z : unramifiedCharacters (normCharacters χ))
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z)
    (m : DynamicOppositeStandardIntertwining.levi χ) (x : rationalPoints G) : ℂ :=
  coefficientTensorMap A
    (TensorProduct.map (inducedEvalAt χ K P A z x) (oppositeDualValue χ hG K hK P P' hδ A z)
      ((tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z).symm w)) m

end Integrand

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}

open ActualCommonLeviV3 ActualConjugateLeviV3
open ActualCommonLeviCoherence (ParabolicPresentation)

section WeylFiber

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "qbar" => oppositeIndex r'
set_option hygiene false in
local notation "rbar" => C.presentation qbar
set_option hygiene false in
local notation "nbar" => oppositeLift C n
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "g" => (compactPoint (C.centralizer_le t.1) K n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "Bg" =>
  conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "zg" => unitaryParameter χg (unitaryConjugateParameter (r).hom g 1)

/-- **One Weyl summand of the weak term at a point of `G(F)`.** For a lift `n` of a Weyl
class and a representative `A`, with the opposite parabolic `P̄'`, the target parabolic `P'`,
the conjugated unitary inducing representation and the unitary parameter of the regularized
weak intertwining term: the inverse of the constant `γ` times `oppositeIntegrand` of the
normalized comparison value of `v`, at the Levi point `m` and the point `x`. -/
def weakIntertwiningSummandFiber (n : C.Lift t q) (A : Representatives a ha mu t)
    (hi : IsMaximalSplitTorus i) (v : Sections t) (m : levi q) (x : rationalPoints G) : ℂ := by
  let P := oppositeParabolic C n
  let P' : ParabolicPresentation χg K :=
    WeylComparison.targetParabolic r r' (d t.1) (d q) (C.centralizer_le t.1)
      n (C.sameCompact t.1 q)
  have hδ := squaredModulus_of_centralSplitTorusCharacter χg i (rbar).cocharacter
    P.centralizer_eq (r').cocharacter P'.centralizer_eq centralSplitTorusCharacter hG hi
  let mχ : DynamicOppositeStandardIntertwining.levi χg := ⟨m.val, by
    change m.val ∈ (Dynamic.centralizer χg).rationalPointSubgroup
    rw [← ((r').levi_eq.symm.trans P'.centralizer_eq)]
    exact m.property⟩
  exact (SourceConstants.gammaReal r K (d t.1).isCompact : ℂ)⁻¹ *
    oppositeIntegrand χg hG K (d t.1).isCompact P P' hδ Bg zg
      (comparedOppositeValue C n A v) mχ x

/-- **Waldspurger IV.2.1 for the regularized weak intertwining term.** For every component
`t`, every index `q` with the same literal Levi, every lift `n` of a Weyl class, every
representative `A` and every `ε > 0`, the unitary parameter times the `ε`-th power of the
modulus character of the opposite parabolic `P̄'` lies in the full convergence domain of the
standard integral from `P̄'` to the target parabolic `P'`, for the conjugated inducing
representation of `A`. -/
def CommonLeviRegularizedFullDomainStatement : Prop :=
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ (n : C.Lift t q) (A : Representatives a ha mu t) (ε : ℝ), 0 < ε →
      zg * modulusParameter χg (rbar).hom (oppositeParabolic C n).centralizer_eq hG ε ∈
        pairFullDomainRegion χg K (d t.1).isCompact (rbar).hom
          (oppositeParabolic C n).centralizer_eq (r').hom
          (conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj))

end WeylFiber

/-- **The Weyl summand `γ⁻¹ c(e_s(u) ⊗ e'_s)(m)` of the weak term.** At an orbit point `ω`,
with the representative chosen by `GlobalSynthesis.componentOrbitPoint_surjective`, this is
`weakIntertwiningSummandFiber` at the point `u` of the radical of `q`. Its integral against the
`ε`-th power of the opposite Iwasawa modulus is the regularized weak intertwining term. -/
def commonLeviWeakIntertwiningSummand (hi : IsMaximalSplitTorus i) (n : C.Lift t q)
    (v : Sections t) (m : levi q) (ω : GlobalForm.OrbitPoint a ha mu t) (u : radical q) : ℂ :=
  weakIntertwiningSummandFiber C n
    (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)) hi v m
    (u : rationalPoints G)

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Waldspurger VI.4.1(ii), equation (6), in the common-Levi case.** Under the hypotheses of
`CommonLeviRegularizedWeakIntertwiningExpansionStatement`, at almost every orbit point `ω` and
for every `u` in the radical of `q`, the weak term is the finite Weyl sum of the summands
`commonLeviWeakIntertwiningSummand`. -/
def CommonLeviWeakTermIntertwiningExpansionStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i),
    q.levi = t.1.levi → LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t) →
    letI := hG.finite_relativeWeylGroup i hi
    let W := SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)
    ∀ (lift : W → C.Lift t q),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      ∀ (v : Sections t) (m : levi q),
        ∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t,
          ∀ u : radical q,
            commonLeviWeakTerm C τ t q v m ω u =
              semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
                (fun w => commonLeviWeakIntertwiningSummand C hi (lift w) v m ω u)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
