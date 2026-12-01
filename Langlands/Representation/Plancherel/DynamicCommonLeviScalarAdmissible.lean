import Langlands.Representation.Plancherel.DynamicCommonLeviScalar

/-! # IV.3 (1) for admissible inducing representations of finite length (target)

Waldspurger 2003, IV.3 (1) (printed pp.285–286): `j_P(π)` does not depend on `P ∈ P(M)`, for the
admissible representations `π` of finite length of `M(F)` of IV.1. The target
`ConditionalDynamicCommonLeviScalarAdmissibleStatement` is the published target
`ConditionalDynamicCommonLeviScalarStatement` with the two further hypotheses
`A.IsAdmissible` and `A.HasFiniteLength` on the inducing representation `A`.
`conditionalDynamicCommonLeviScalarAdmissible_of_general` derives it from the general target.
-/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel

open Aubert.General UnramifiedOperatorFamily
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open StandardIntertwining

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

set_option hygiene false in
local notation "Aψ" => (changeRepresentation χ ψ hM A)

/-- **Target (Waldspurger IV.3 (1) for admissible `A` of finite length, transport form).** The
data and conclusion are those of `ConditionalDynamicCommonLeviScalarStatement`; the inducing
representation `A` of `M(F)` is moreover admissible and of finite length. -/
def ConditionalDynamicCommonLeviScalarAdmissibleStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [Smooth G.X.hom]
    (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hRefl : RelativeRootReflectionExistenceStatement.{u})
    (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
    (hM : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (K : OpenSubgroup (RationalPoint F G.X))
    (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (_hs : CommonLeviSplitting.IsCommonLeviSplitting K χ ψ)
    (hPK : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic χ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic χ, ∃ k : K,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hPK' : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic ψ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK' : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic ψ, ∃ k : K,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (_hA : A.IsAdmissible) (_hfl : A.HasFiniteLength)
    (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A)
    (q : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A)
    {DForward DReverse : Set (unramifiedCharacters (normCharacters χ))}
    (_hDForward : IsOpen DForward) (hneForward : DForward.Nonempty)
    (hDForwardΩ : DForward ⊆ forwardFullDomainRegion χ K hK A)
    (_hDReverse : IsOpen DReverse) (hneReverse : DReverse.Nonempty)
    (hDReverseΩ : DReverse ⊆ reverseFullDomainRegion χ K hK A)
    {D : Set (unramifiedCharacters (normCharacters χ))}
    (_hD : IsOpen D) (hne : D.Nonempty)
    (hi : ∀ z ∈ D,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible)
    (p' : ForwardContinuation ψ hRefl hCST hG K hK hPK' hOppK' Aψ)
    (q' : ReverseContinuation ψ hRefl hCST hG K hK hPK' hOppK' Aψ)
    {DForward' DReverse' : Set (unramifiedCharacters (normCharacters ψ))}
    (_hDForward' : IsOpen DForward') (hneForward' : DForward'.Nonempty)
    (hDForwardΩ' : DForward' ⊆ forwardFullDomainRegion ψ K hK Aψ)
    (_hDReverse' : IsOpen DReverse') (hneReverse' : DReverse'.Nonempty)
    (hDReverseΩ' : DReverse' ⊆ reverseFullDomainRegion ψ K hK Aψ)
    {D' : Set (unramifiedCharacters (normCharacters ψ))}
    (_hD' : IsOpen D') (hne' : D'.Nonempty)
    (hi' : ∀ z ∈ D',
      (UnramifiedLeviInduction (decomposition ψ) (radical_isClosed ψ)
        (leviNormCharacters ψ) (parameterTransport ψ z) Aψ).IsIrreducible),
    conditionalCanonicalRationalScalar ψ hRefl hCST hG K hK hPK' hOppK' Aψ
        p' q' hneForward' hDForwardΩ' hneReverse' hDReverseΩ' hne' hi' =
      rationalUnramifiedFunctionFieldEquiv
        (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
        (parameterProjection_continuous ψ) (parameterScheme_isConnectedReductive ψ hG)
        (parameterChangeIso χ ψ hM)
        (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
          p q hneForward hDForwardΩ hneReverse hDReverseΩ hne hi)

/-- The general target implies the admissible finite-length target. -/
theorem conditionalDynamicCommonLeviScalarAdmissible_of_general
    (h : ConditionalDynamicCommonLeviScalarStatement.{u, uV}) :
    ConditionalDynamicCommonLeviScalarAdmissibleStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ _ χ ψ hRefl hCST hG hM K hK hs hPK hOppK hPK' hOppK' A _ _ p q
    DForward DReverse hDForward hneForward hDForwardΩ hDReverse hneReverse hDReverseΩ D hD hne hi
    p' q' DForward' DReverse' hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse'
    hDReverseΩ' D' hD' hne' hi'
  exact h χ ψ hRefl hCST hG hM K hK hs hPK hOppK hPK' hOppK' A p q hDForward hneForward
    hDForwardΩ hDReverse hneReverse hDReverseΩ hD hne hi p' q' hDForward' hneForward' hDForwardΩ'
    hDReverse' hneReverse' hDReverseΩ' hD' hne' hi'

end Langlands.Plancherel
