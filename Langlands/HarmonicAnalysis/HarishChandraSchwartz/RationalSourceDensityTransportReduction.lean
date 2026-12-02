import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceAssociationTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitDensitySymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSource
import Langlands.Representation.Plancherel.DynamicOppositeConjugationScalarProof
import Langlands.Representation.Plancherel.SpecialCompactCommonLeviSplitting
import Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissible
import Langlands.GroupScheme.Rational.CocharacterCentralizerPointDetection
import Langlands.Representation.Plancherel.RationalPlancherelConstantCommonLevi

/-! # The density transport of Remarque VII.2.4 from IV.3 (1) and the special splitting

`rationalSourceDensityTransport_of_commonLevi` derives `RationalSourceDensityTransportStatement`,
the invariance `μ(sω) = μ(ω)` of Waldspurger's Lemme V.2.1 at a special-vertex compact, from
IV.3 (1) for admissible inducing representations of finite length
(`ConditionalDynamicCommonLeviScalarAdmissibleStatement`) and the common-Levi splitting of a
special compact (`SpecialCompactSplitsAlongStatement`). The density at an orbit representative
is the constant `∏ γ(M_α|M)²` times `j⁻¹` at the trivial character
(`SourceForm.orbitDensity_representative`); the scalar is moved by conjugation along the compact
Weyl lift and the change of parabolic (`rationalUnitaryValue_conjugate_change`), and the
constant by the common-Levi independence of the rank-one products
(`SourceConstants.plancherelDensityConstant_eq_of_conjugate_centralizer`). -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General

namespace Langlands.Plancherel

/-! ### Values of transported rational functions at the trivial character -/

section FunctionFieldValue

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom]
  (hH : GroupScheme.IsConnectedReductive H) (hG : GroupScheme.IsConnectedReductive G)

local instance densityTransportPointTopologyG : TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X
local instance densityTransportPointTopologyH : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

set_option hygiene false in
local notation "Φ" e => rationalUnramifiedFunctionFieldEquiv
  (continuous_rationalValuationImageProjection H) hH
  (continuous_rationalValuationImageProjection G) hG e

/-- The transport of a rational function along a group-scheme isomorphism is regular on the
unitary characters if the function is. -/
theorem RationalFunctionUnitaryRegular.functionFieldEquiv (e : H ≅ G)
    {f : rationalUnramifiedFunctionField H (continuous_rationalValuationImageProjection H) hH}
    (hf : RationalFunctionUnitaryRegular H hH f) :
    RationalFunctionUnitaryRegular G hG ((Φ e) f) := by
  intro z
  obtain ⟨m, n, hn, hfmn⟩ := hf (rationalUnitaryUnramifiedCharacterRestrict e.hom z)
  refine ⟨rationalUnramifiedRegularFunctionsEquiv e m,
    rationalUnramifiedRegularFunctionsEquiv e n, ?_, ?_⟩
  · rw [rationalUnramifiedRegularFunctionsEquiv_apply, rationalUnramifiedRegularFunctionsMap_apply]
    exact hn
  · rw [hfmn, map_div₀, rationalUnramifiedFunctionFieldEquiv_algebraMap,
      rationalUnramifiedFunctionFieldEquiv_algebraMap]

/-- The transport of a rational function along a group-scheme isomorphism has, at the trivial
unitary character, the value of the function there. -/
theorem rationalUnitaryValue_functionFieldEquiv_one (e : H ≅ G)
    {f : rationalUnramifiedFunctionField H (continuous_rationalValuationImageProjection H) hH}
    (hf : RationalFunctionUnitaryRegular H hH f)
    (hf' : RationalFunctionUnitaryRegular G hG ((Φ e) f)) :
    rationalUnitaryValue G hG ((Φ e) f) hf' 1 = rationalUnitaryValue H hH f hf 1 := by
  obtain ⟨m, n, hn, hfmn⟩ := hf 1
  have hone : rationalUnramifiedCharacterRestrict e.hom (unitaryToUnramified G 1) =
      unitaryToUnramified H 1 := by
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    rfl
  have hn' : (rationalUnramifiedRegularFunctionsEquiv e n).val (unitaryToUnramified G 1) ≠ 0 := by
    rw [rationalUnramifiedRegularFunctionsEquiv_apply, rationalUnramifiedRegularFunctionsMap_apply,
      hone]
    exact hn
  rw [rationalUnitaryValue_eq H hH hf 1 hn hfmn,
    rationalUnitaryValue_eq G hG hf' 1 hn'
      (by rw [hfmn, map_div₀, rationalUnramifiedFunctionFieldEquiv_algebraMap,
        rationalUnramifiedFunctionFieldEquiv_algebraMap]),
    rationalUnramifiedRegularFunctionsEquiv_apply, rationalUnramifiedRegularFunctionsMap_apply,
    rationalUnramifiedRegularFunctionsEquiv_apply, rationalUnramifiedRegularFunctionsMap_apply,
    hone]

end FunctionFieldValue

/-! ### Scalar data of square-integrable inducing representations -/

section ScalarData

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (hPK : ∀ x : RationalPoint F G.X,
    ∃ p : parabolic χ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hOppK : ∀ x : RationalPoint F G.X,
    ∃ p : oppositeParabolic χ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))

/-- The inputs of the canonical scalar `conditionalCanonicalRationalScalar` of `A` for the
opposite pair of `χ` and the compact `K`, besides `χ`, `K` and the factorizations: the two
whole-operator continuations, nonempty open convergence sets and a nonempty open set of
characters at which the induced representations are irreducible. -/
structure OppositeScalarData (A : SmoothRep.{0, u, uV} ℂ (levi χ)) where
  forward : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A
  reverse : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A
  forwardDomain : Set (unramifiedCharacters (normCharacters χ))
  forwardOpen : IsOpen forwardDomain
  forwardNonempty : forwardDomain.Nonempty
  forwardContained : forwardDomain ⊆ forwardFullDomainRegion χ K hK A
  reverseDomain : Set (unramifiedCharacters (normCharacters χ))
  reverseOpen : IsOpen reverseDomain
  reverseNonempty : reverseDomain.Nonempty
  reverseContained : reverseDomain ⊆ reverseFullDomainRegion χ K hK A
  irreducibleDomain : Set (unramifiedCharacters (normCharacters χ))
  irreducibleOpen : IsOpen irreducibleDomain
  irreducibleNonempty : irreducibleDomain.Nonempty
  irreducible : ∀ z ∈ irreducibleDomain,
    (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
      (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible

namespace OppositeScalarData

variable {χ hRefl hCST hG K hK hPK hOppK}

/-- The canonical scalar `j_P` computed from the data. -/
abbrev scalar {A : SmoothRep.{0, u, uV} ℂ (levi χ)}
    (P : OppositeScalarData χ hRefl hCST hG K hK hPK hOppK A) :=
  conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A P.forward P.reverse
    P.forwardNonempty P.forwardContained P.reverseNonempty P.reverseContained
    P.irreducibleNonempty P.irreducible

variable (hRefl hCST hK hPK hOppK)

/-- An irreducible representation that is square integrable modulo a central subgroup has
scalar data: continuations and convergence sets by
`actualOppositeFullDomainContinuation_of_isHaarMeasure`, and an open irreducibility locus by
`DynamicCommonLeviIrreducibility.hasOpenIrreducibilityLocus`. -/
theorem nonempty (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hi : A.IsIrreducible)
    (C : Subgroup (levi χ)) [C.Normal] (hC : C ≤ Subgroup.center (levi χ))
    [MeasurableSpace (levi χ ⧸ C)] [BorelSpace (levi χ ⧸ C)]
    (mu : Measure (levi χ ⧸ C)) [mu.IsHaarMeasure]
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation mu) :
    Nonempty (OppositeScalarData χ hRefl hCST hG K hK hPK hOppK A) := by
  obtain ⟨⟨⟨p⟩, DF, hDF, hneF, hsubF⟩, ⟨⟨q⟩, DR, hDR, hneR, hsubR⟩⟩ :=
    actualOppositeFullDomainContinuation_of_isHaarMeasure χ hG K hK hPK
      hOppK A hi C hC mu hsq
  obtain ⟨D, hD, hne, hirr⟩ := DynamicCommonLeviIrreducibility.hasOpenIrreducibilityLocus
    χ χ rfl A hG hi C hC mu hsq
  exact ⟨⟨p, q, DF, hDF, hneF, hsubF, DR, hDR, hneR, hsubR, D, hD, hne, hirr⟩⟩

/-- Scalar data for the pullback of an irreducible representation of a topological group `M`
that is square integrable modulo a central subgroup, along a topological group isomorphism
`levi χ ≃ M`. -/
theorem nonempty_pullback {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (e : levi χ ≃ₜ* M) (A : SmoothRep.{0, u, uV} ℂ M) (hi : A.IsIrreducible)
    (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
    [MeasurableSpace (M ⧸ C)] [BorelSpace (M ⧸ C)]
    (mu : Measure (M ⧸ C)) [mu.IsHaarMeasure]
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation mu) :
    Nonempty (OppositeScalarData χ hRefl hCST hG K hK hPK hOppK (SmoothRep.pullback e A)) := by
  let : MeasurableSpace (levi χ ⧸ C.comap e.toMonoidHom) := borel _
  have : BorelSpace (levi χ ⧸ C.comap e.toMonoidHom) := ⟨rfl⟩
  exact nonempty hRefl hCST hK hPK hOppK (SmoothRep.pullback e A)
    ((isIrreducible_comp_continuousMulEquiv_iff A.representation e).mpr hi)
    (C.comap e.toMonoidHom) (centralSubgroup_comap_le_center e C hC)
    (centralSubgroupPullbackMeasure e C mu)
    (isSquareIntegrableModCentralSubgroup_pullback e C mu hC A.representation hsq)

/-- An irreducible representation that is square integrable modulo a central subgroup is
admissible and of finite length after pullback along a topological group isomorphism. -/
theorem admissible_finiteLength_pullback {M : Type u} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] (e : levi χ ≃ₜ* M) (A : SmoothRep.{0, u, uV} ℂ M)
    (hi : A.IsIrreducible) (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
    [MeasurableSpace (M ⧸ C)] [BorelSpace (M ⧸ C)]
    (mu : Measure (M ⧸ C)) [mu.IsHaarMeasure]
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation mu) :
    (SmoothRep.pullback e A).IsAdmissible ∧ (SmoothRep.pullback e A).HasFiniteLength := by
  let : MeasurableSpace (levi χ ⧸ C.comap e.toMonoidHom) := borel _
  have : BorelSpace (levi χ ⧸ C.comap e.toMonoidHom) := ⟨rfl⟩
  exact ⟨(isSquareIntegrableModCentralSubgroup_pullback e C mu hC A.representation hsq).1,
    SmoothRep.hasFiniteLength_of_isIrreducible
      ((isIrreducible_comp_continuousMulEquiv_iff A.representation e).mpr hi)⟩

end OppositeScalarData

end ScalarData

/-! ### The canonical scalar under conjugation into a Levi with a second parabolic -/

section ConjugateChange

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)

/-- **The value of `j⁻¹` at the trivial character is preserved by conjugation followed by a
change of parabolic.** Let `g ∈ K` and let `ψ` be a cocharacter with the Levi of `gχg⁻¹`, such
that `K` splits along the four pairs of `gχg⁻¹` and `ψ`. For an irreducible `B = X ∘ e` square
integrable modulo a central subgroup, the canonical scalar of the representation
`changeRepresentation (gB)` of `Z_G(ψ)(F)` is the transport of that of `B` along
`Int(g)` (IV.3 (3), `conditionalDynamicOppositeConjugationScalar`) and the change of parabolic
(IV.3 (1)). The inverses have the same value at the trivial unitary character when the inverse
of the source scalar is regular at the unitary characters. -/
theorem rationalUnitaryValue_conjugate_change
    (hIV : ConditionalDynamicCommonLeviScalarAdmissibleStatement.{u, uV}) [Smooth G.X.hom]
    (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hRefl : RelativeRootReflectionExistenceStatement.{u})
    (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
    (g : RationalPoint F G.X) (hM : Dynamic.centralizer ψ = Dynamic.centralizer χg)
    (K₁ K₂ : OpenSubgroup (RationalPoint F G.X))
    (hK₁ : IsCompact (K₁ : Set (RationalPoint F G.X)))
    (hK₂ : IsCompact (K₂ : Set (RationalPoint F G.X))) (hK : K₂ = K₁) (hg : g ∈ K₁)
    (hs : StandardIntertwining.CommonLeviSplitting.IsCommonLeviSplitting K₁ χg ψ)
    (hPK : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic χ, ∃ k : K₁, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic χ, ∃ k : K₁,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hPK' : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic ψ, ∃ k : K₂, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK' : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic ψ, ∃ k : K₂,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (e : levi χ ≃ₜ* M) (X : SmoothRep.{0, u, uV} ℂ M) (hi : X.IsIrreducible)
    (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
    [MeasurableSpace (M ⧸ C)] [BorelSpace (M ⧸ C)]
    (mu : Measure (M ⧸ C)) [mu.IsHaarMeasure]
    (hsq : IsSquareIntegrableModCentralSubgroup C hC X.representation mu)
    (P : OppositeScalarData χ hRefl hCST hG K₁ hK₁ hPK hOppK (SmoothRep.pullback e X))
    (P' : OppositeScalarData ψ hRefl hCST hG K₂ hK₂ hPK' hOppK'
      (changeRepresentation χg ψ hM (conjugateRepresentation χ g (SmoothRep.pullback e X))))
    (hreg : RationalFunctionUnitaryRegular (parameterScheme χ)
      (parameterScheme_isConnectedReductive χ hG) P.scalar⁻¹) :
    ∃ hreg' : RationalFunctionUnitaryRegular (parameterScheme ψ)
        (parameterScheme_isConnectedReductive ψ hG) P'.scalar⁻¹,
      rationalUnitaryValue (parameterScheme ψ) (parameterScheme_isConnectedReductive ψ hG)
          P'.scalar⁻¹ hreg' 1 =
        rationalUnitaryValue (parameterScheme χ) (parameterScheme_isConnectedReductive χ hG)
          P.scalar⁻¹ hreg 1 := by
  subst hK
  have hPKg : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic χg, ∃ k : K₂, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X) := by
    have h := conjugate_parabolic_mul_compact χ g K₂ hPK
    rwa [RationalDynamicSource.conjugateCompact_eq_self g K₂ hg] at h
  have hOppKg : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic χg, ∃ k : K₂,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X) := by
    have h := conjugate_oppositeParabolic_mul_compact χ g K₂ hOppK
    rwa [RationalDynamicSource.conjugateCompact_eq_self g K₂ hg] at h
  obtain ⟨Pg⟩ : Nonempty (OppositeScalarData χg hRefl hCST hG K₂ hK₁ hPKg hOppKg
      (conjugateRepresentation χ g (SmoothRep.pullback e X))) :=
    OppositeScalarData.nonempty_pullback hRefl hCST hK₁ hPKg hOppKg
      ((leviConjugation χ g).symm.trans e) X hi C hC mu hsq
  obtain ⟨hadm, hfl⟩ : (conjugateRepresentation χ g (SmoothRep.pullback e X)).IsAdmissible ∧
      (conjugateRepresentation χ g (SmoothRep.pullback e X)).HasFiniteLength :=
    OppositeScalarData.admissible_finiteLength_pullback ((leviConjugation χ g).symm.trans e) X hi
      C hC mu hsq
  have h1 : P'.scalar = rationalUnramifiedFunctionFieldEquiv
      (parameterProjection_continuous χg) (parameterScheme_isConnectedReductive χg hG)
      (parameterProjection_continuous ψ) (parameterScheme_isConnectedReductive ψ hG)
      (parameterChangeIso χg ψ hM) Pg.scalar :=
    hIV χg ψ hRefl hCST hG hM K₂ hK₁ hs hPKg hOppKg hPK' hOppK' _ hadm hfl
      Pg.forward Pg.reverse Pg.forwardOpen Pg.forwardNonempty Pg.forwardContained
      Pg.reverseOpen Pg.reverseNonempty Pg.reverseContained Pg.irreducibleOpen
      Pg.irreducibleNonempty Pg.irreducible
      P'.forward P'.reverse P'.forwardOpen P'.forwardNonempty P'.forwardContained
      P'.reverseOpen P'.reverseNonempty P'.reverseContained P'.irreducibleOpen
      P'.irreducibleNonempty P'.irreducible
  have h2 : Pg.scalar = rationalUnramifiedFunctionFieldEquiv
      (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
      (parameterProjection_continuous χg) (parameterScheme_isConnectedReductive χg hG)
      (parameterConjugationIso χ g) P.scalar :=
    conditionalDynamicOppositeConjugationScalar_of_eq conditionalDynamicOppositeConjugationScalar
      χ hRefl hCST hG g K₂ hK₁ hPK hOppK _
      P.forward P.reverse P.forwardOpen P.forwardNonempty P.forwardContained
      P.reverseOpen P.reverseNonempty P.reverseContained P.irreducibleOpen
      P.irreducibleNonempty P.irreducible
      K₂ (RationalDynamicSource.conjugateCompact_eq_self g K₂ hg) hK₁ hPKg hOppKg
      Pg.forward Pg.reverse Pg.forwardOpen Pg.forwardNonempty Pg.forwardContained
      Pg.reverseOpen Pg.reverseNonempty Pg.reverseContained Pg.irreducibleOpen
      Pg.irreducibleNonempty Pg.irreducible
  have hinv : P'.scalar⁻¹ = rationalUnramifiedFunctionFieldEquiv
      (continuous_rationalValuationImageProjection (parameterScheme χg))
      (parameterScheme_isConnectedReductive χg hG)
      (continuous_rationalValuationImageProjection (parameterScheme ψ))
      (parameterScheme_isConnectedReductive ψ hG)
      (parameterChangeIso χg ψ hM) (rationalUnramifiedFunctionFieldEquiv
        (continuous_rationalValuationImageProjection (parameterScheme χ))
        (parameterScheme_isConnectedReductive χ hG)
        (continuous_rationalValuationImageProjection (parameterScheme χg))
        (parameterScheme_isConnectedReductive χg hG)
        (parameterConjugationIso χ g) P.scalar⁻¹) := by
    rw [map_inv₀, map_inv₀, ← h2, ← h1]
  have r1 := RationalFunctionUnitaryRegular.functionFieldEquiv
    (parameterScheme_isConnectedReductive χ hG) (parameterScheme_isConnectedReductive χg hG)
    (parameterConjugationIso χ g) hreg
  have r2 := RationalFunctionUnitaryRegular.functionFieldEquiv
    (parameterScheme_isConnectedReductive χg hG) (parameterScheme_isConnectedReductive ψ hG)
    (parameterChangeIso χg ψ hM) r1
  refine ⟨hinv ▸ r2, ?_⟩
  rw [rationalUnitaryValue_congr (parameterScheme ψ) (parameterScheme_isConnectedReductive ψ hG)
      hinv (hinv ▸ r2) r2,
    rationalUnitaryValue_functionFieldEquiv_one (parameterScheme_isConnectedReductive χg hG)
      (parameterScheme_isConnectedReductive ψ hG) (parameterChangeIso χg ψ hM) r1 r2,
    rationalUnitaryValue_functionFieldEquiv_one (parameterScheme_isConnectedReductive χ hG)
      (parameterScheme_isConnectedReductive χg hG) (parameterConjugationIso χ g) hreg r1]

end ConjugateChange

end Langlands.Plancherel

/-! ### The density at an orbit representative -/

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceForm

open Langlands.Plancherel
open DynamicOppositeCanonicalScalar RationalDynamicSource RationalPlancherelDensity
open SourceDensity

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
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {t : SemistandardSpectralIndex i} (hG : IsConnectedReductive G)
  (model : LeviModel t) (r : CocharacterPresentation hG t)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ model.scheme)
  (ha : IsSplitComponent a)
  [(model.splitCenter a).Normal] [MeasurableSpace (levi t ⧸ model.splitCenter a)]
  [BorelSpace (levi t ⧸ model.splitCenter a)]
  (mu : Measure (levi t ⧸ model.splitCenter a)) [mu.IsHaarMeasure]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi t))
  (hsq : IsSquareIntegrableModCentralSubgroup (model.splitCenter a)
    (model.splitCenter_le_center a ha) π.obj.representation mu)
  (q : OrbitPacketData r π)

local instance densityTransportModelAffineHom : IsAffineHom model.scheme.X.hom :=
  model.reductive.isAffineHom
local instance densityTransportModelAffine : IsAffine model.scheme.X.left :=
  isAffine_of_isAffineHom model.scheme.X.hom
local instance densityTransportModelSmooth : Smooth model.scheme.X.hom := model.reductive.smooth
local instance densityTransportModelFiniteType : LocallyOfFiniteType model.scheme.X.hom :=
  inferInstance
local instance densityTransportModelTopology : TopologicalSpace (rationalPoints model.scheme) :=
  rationalPointTopology F model.scheme.X

set_option hygiene false in
local notation "χ" => CommGroupScheme.groupHom r.cocharacter ≫ i
set_option hygiene false in
local notation "MS" => DynamicOppositeStandardIntertwining.parameterScheme
  (CommGroupScheme.groupHom r.cocharacter ≫ i)
set_option hygiene false in
local notation "hMS" => DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive
  (CommGroupScheme.groupHom r.cocharacter ≫ i) hG
set_option hygiene false in
local notation "CM" => model.splitCenter a
set_option hygiene false in
local notation "hCM" => model.splitCenter_le_center a ha
set_option hygiene false in
local notation "e" => r.literalLeviHomeomorph

omit [BorelSpace (levi t ⧸ model.splitCenter a)] in
/-- **The density at an orbit representative.** Let `A` be an inducing representative in the
unitary orbit of `π`, and let `B` be a representation of the dynamic Levi equivalent to the
pullback of `A`, with scalar data at the compact of `q`. Then `j_P(B)⁻¹` is regular on the
unitary characters and the density at the class of `A` is
`plancherelDensityConstant · j_P(B)⁻¹(1)`. -/
theorem orbitDensity_representative (Arep : UnitaryOrbitRepresentative model.normCharacters π)
    (B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (b : (SmoothRep.pullback e Arep.val.obj).representation.Equiv B.representation)
    (P : OppositeScalarData χ q.reflection q.centralCharacters hG q.compact q.isCompact
      q.factorization q.oppositeFactorization B) :
    ∃ hreg : RationalFunctionUnitaryRegular MS hMS P.scalar⁻¹,
      orbitDensity hG model r π CM hCM mu hsq q
          (unitaryOrbitRepresentativeDiscreteSeriesOrbit model.normCharacters π CM hCM mu hsq
            Arep) =
        (plancherelDensityConstant i r.cocharacter q.compact q.isCompact : ℂ) *
          rationalUnitaryValue MS hMS P.scalar⁻¹ hreg 1 := by
  obtain ⟨z, hz⟩ := Arep.property
  have hpt : unitaryOrbitRepresentativeDiscreteSeriesOrbit model.normCharacters π CM hCM mu hsq
      Arep = discreteSeriesOrbitMap CM hCM mu model.normCharacters
        (discreteSeriesClass CM hCM mu π hsq) z :=
    Subtype.ext (Subtype.ext hz.symm)
  obtain ⟨e0⟩ := Quotient.exact hz
  let a0 := SmoothRep.equivOfIso
    ((irreducibleAdmissibleProperty (k := ℂ) (G := levi t)).ι.mapIso e0)
  let τ := DynamicOppositeStandardIntertwining.parameterTransport χ
    (unitaryToUnramified MS (characterRestrict model r z))
  have hτ : ∀ h, τ.val.toMonoidHom h =
      (unitaryUnramifiedInclusion model.normCharacters z).val.toMonoidHom (e h) := by
    intro h
    change (characterRestrict model r z).val
      ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm h) = _
    rw [SourceDensity.characterRestrict_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  let a1 := twistEquivPullback e (B := π.obj) (C := Arep.val.obj)
    (unramifiedCharacter_isOpen_ker model.normCharacters
      (unitaryUnramifiedInclusion model.normCharacters z))
    (unramifiedCharacter_isOpen_ker (DynamicOppositeStandardIntertwining.leviNormCharacters χ) τ)
    hτ a0
  let a2 := a1.trans b
  have hj := DynamicOppositeScalarTwist.conditionalCanonicalRationalScalar_twist χ q.compact
    q.isCompact (unitaryToUnramified MS (characterRestrict model r z)) a2 q.reflection
    q.centralCharacters hG q.factorization q.oppositeFactorization q.forward q.reverse
    q.forwardNonempty q.forwardContained q.reverseNonempty q.reverseContained q.irreducibleOpen
    q.irreducibleNonempty q.irreducible P.forward P.reverse P.forwardOpen P.forwardNonempty
    P.forwardContained P.reverseOpen P.reverseNonempty P.reverseContained P.irreducibleNonempty
    P.irreducible
  have hinv : P.scalar⁻¹ =
      rationalUnramifiedFunctionFieldTranslation MS
        (continuous_rationalValuationImageProjection MS) hMS
        (unitaryToUnramified MS (characterRestrict model r z))
        (conditionalCanonicalRationalScalar χ q.reflection q.centralCharacters hG q.compact
          q.isCompact q.factorization q.oppositeFactorization (SmoothRep.pullback e π.obj)
          q.forward q.reverse q.forwardNonempty q.forwardContained q.reverseNonempty
          q.reverseContained q.irreducibleNonempty q.irreducible)⁻¹ := by
    rw [OppositeScalarData.scalar, hj, map_inv₀]
  have hregB : RationalFunctionUnitaryRegular MS hMS P.scalar⁻¹ :=
    hinv ▸ q.inverseRegular.translation MS hMS (characterRestrict model r z)
  refine ⟨hregB, ?_⟩
  have key := plancherelWeight_twist i r.cocharacter q.reflection q.centralCharacters hG
    q.compact q.isCompact q.factorization q.oppositeFactorization (characterRestrict model r z) a2
    q.forward q.reverse q.forwardNonempty q.forwardContained q.reverseNonempty
    q.reverseContained q.irreducibleOpen q.irreducibleNonempty q.irreducible q.inverseRegular
    P.forward P.reverse P.forwardOpen P.forwardNonempty P.forwardContained P.reverseOpen
    P.reverseNonempty P.reverseContained P.irreducibleNonempty P.irreducible hregB 1
  rw [mul_one] at key
  rw [hpt, orbitDensity, orbitPlancherelWeight_orbitMap, ← key, plancherelWeight_eq]

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceForm

/-! ### A compact Weyl lift and a second cocharacter with the conjugate Levi -/

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceConstants

open Langlands.Plancherel RationalPlancherelDensity
open StandardIntertwining.CommonLeviSplitting

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- If `Z_G(ζ₂) = n Z_G(ζ) n⁻¹` for a normalizing point `n` of the maximal split torus, the
pairings of `n · ζ` and of `ζ₂` vanish at the same relative roots. -/
theorem pairing_zero_iff_of_conjugate_centralizer (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i)
    (n : normalizerPoints i) (ζ ζ₂ : cocharacterLattice S)
    (h : Dynamic.centralizer (CommGroupScheme.groupHom ζ₂ ≫ i) =
      Dynamic.centralizer ((CommGroupScheme.groupHom ζ ≫ i) ≫
        (G.innerIso (n : rationalPoints G)).hom)) :
    ∀ α ∈ relativeRoots i,
      latticePairing S α (cocharacterAut (normalizingAut i n) ζ) = 0 ↔
        latticePairing S α ζ₂ = 0 := by
  have : Smooth G.X.hom := hG.smooth
  have hc : Dynamic.centralizer
      (CommGroupScheme.groupHom (cocharacterAut (normalizingAut i n) ζ) ≫ i) =
      Dynamic.centralizer (CommGroupScheme.groupHom ζ₂ ≫ i) := by
    rw [groupHom_cocharacterAut_comp]
    exact h.symm
  intro α hα
  exact ⟨root_zero_imp_of_dynamicCentralizer_rationalPoints_le hi.1.1 i
      (cocharacterAut (normalizingAut i n) ζ) ζ₂ (by rw [hc]) hα,
    root_zero_imp_of_dynamicCentralizer_rationalPoints_le hi.1.1 i ζ₂
      (cocharacterAut (normalizingAut i n) ζ) (by rw [hc]) hα⟩

/-- **Common-Levi splitting at a special compact.** If `Z_G(ζ₂) = n Z_G(ζ) n⁻¹` for a normalizing
point `n`, a compact with Weyl representatives and the parabolic factorizations of a generic
cocharacter has the common-Levi splitting for `n ζ n⁻¹` and `ζ₂`, given the special-compact
splitting statement. -/
theorem isCommonLeviSplitting_of_conjugate_centralizer
    (hSplit : SpecialCompactSplitsAlongStatement.{u}) (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G))
    (hW : BruhatTits.SpecialCompact.HasWeylRepresentatives i K.toSubgroup)
    (hF : BruhatTits.SpecialCompact.HasParabolicFactorization i ν K.toSubgroup)
    (n : normalizerPoints i) (ζ ζ₂ : cocharacterLattice S)
    (h : Dynamic.centralizer (CommGroupScheme.groupHom ζ₂ ≫ i) =
      Dynamic.centralizer ((CommGroupScheme.groupHom ζ ≫ i) ≫
        (G.innerIso (n : rationalPoints G)).hom)) :
    IsCommonLeviSplitting K
      ((CommGroupScheme.groupHom ζ ≫ i) ≫ (G.innerIso (n : rationalPoints G)).hom)
      (CommGroupScheme.groupHom ζ₂ ≫ i) := by
  have : Smooth G.X.hom := hG.smooth
  have hz := pairing_zero_iff_of_conjugate_centralizer hG hi n ζ ζ₂ h
  have hneg : ∀ ξ ξ' : cocharacterLattice S,
      (∀ α ∈ relativeRoots i, latticePairing S α ξ = 0 ↔ latticePairing S α ξ' = 0) →
        ∀ α ∈ relativeRoots i, latticePairing S α ξ = 0 ↔ latticePairing S α (-ξ') = 0 :=
    fun ξ ξ' hξ α hα => by
      rw [map_neg, neg_eq_zero]
      exact hξ α hα
  rw [← groupHom_cocharacterAut_comp]
  refine ⟨hSplit hG hi hν K hW hF _ ζ₂ hz, ?_,
    hSplit hG hi hν K hW hF ζ₂ _ fun α hα => (hz α hα).symm, ?_⟩
  · have hs := hSplit hG hi hν K hW hF _ (-ζ₂) (hneg _ _ hz)
    rw [groupHom_neg_comp_eq_oppositeCocharacter] at hs
    exact hs
  · have hs := hSplit hG hi hν K hW hF ζ₂ _ (hneg _ _ fun α hα => (hz α hα).symm)
    rw [groupHom_neg_comp_eq_oppositeCocharacter] at hs
    exact hs

/-- At a fixed cocharacter, equal compacts give equal Plancherel constants. -/
theorem plancherelDensityConstant_congr (ζ : cocharacterLattice S)
    {K₁ K₂ : OpenSubgroup (rationalPoints G)} (h : K₁ = K₂)
    (hK₁ : IsCompact (K₁ : Set (rationalPoints G)))
    (hK₂ : IsCompact (K₂ : Set (rationalPoints G))) :
    plancherelDensityConstant i ζ K₁ hK₁ = plancherelDensityConstant i ζ K₂ hK₂ := by
  subst h
  rfl

/-- **The Plancherel constant under a compact Weyl lift.** If `Z_G(ζ₂) = n Z_G(ζ) n⁻¹` for a
normalizing point `n` in a compact `K` with Weyl representatives and the parabolic
factorizations of a generic cocharacter, the constants `∏ γ(M_α|M)²` of `ζ` and `ζ₂` at `K`
agree. -/
theorem plancherelDensityConstant_eq_of_conjugate_centralizer (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hW : BruhatTits.SpecialCompact.HasWeylRepresentatives i K.toSubgroup)
    (hF : BruhatTits.SpecialCompact.HasParabolicFactorization i ν K.toSubgroup)
    (n : normalizerPoints i) (hn : (n : rationalPoints G) ∈ K) (ζ ζ₂ : cocharacterLattice S)
    (h : Dynamic.centralizer (CommGroupScheme.groupHom ζ₂ ≫ i) =
      Dynamic.centralizer ((CommGroupScheme.groupHom ζ ≫ i) ≫
        (G.innerIso (n : rationalPoints G)).hom)) :
    plancherelDensityConstant i ζ₂ K hK = plancherelDensityConstant i ζ K hK := by
  have : Smooth G.X.hom := hG.smooth
  have : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  have hKs : ∀ (ξ : cocharacterLattice S)
      (x : (Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ i)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F))))),
      (x : rationalPoints G) ∈ K →
        (Dynamic.limitHom (CommGroupScheme.groupHom ξ ≫ i)
          (Over.mk (𝟙 (Spec (CommRingCat.of F)))) x : rationalPoints G) ∈ K := fun ξ =>
    (RationalDynamicSource.compact_split_iff_limit_stable (CommGroupScheme.groupHom ξ ≫ i)
      K).mp fun m u =>
        BruhatTits.SpecialCompact.mul_mem_iff_of_weylRepresentatives hG hi hν hW hF ξ m.2 u.2
  have hz := pairing_zero_iff_of_conjugate_centralizer hG hi n ζ ζ₂ h
  unfold plancherelDensityConstant
  rw [← RationalDynamicSource.rankOneGammaProduct_eq_of_pairing_zero_iff K hK hG hi hKs hz,
    rankOneGammaProduct_eq_of_normalizer_mem_compact n ζ K hK hn]

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceConstants

/-! ### The density transport -/

namespace Langlands.HarishChandraSchwartz

open Langlands.Plancherel RationalSemistandard
open DynamicOppositeCanonicalScalar RationalDynamicSource RationalPlancherelDensity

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
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

set_option maxHeartbeats 4000000 in
/-- **The density transport at the source compact (Remarque VII.2.4, Lemme V.2.1)**, from
IV.3 (1) for admissible representations of finite length and the common-Levi splitting of a
special compact. At a special-vertex compact `K` with packet data at `K`, the density `μ` takes
the same value at corresponding points of two orbits related by a compact Weyl lift `n`. -/
theorem rationalSourceDensityTransport_of_commonLevi
    (hIV : ConditionalDynamicCommonLeviScalarAdmissibleStatement.{u, uV})
    (hSplit : StandardIntertwining.CommonLeviSplitting.SpecialCompactSplitsAlongStatement.{u}) :
    RationalSourceDensityTransportStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν K hK _ hspecial T a ha _ _ _ mu _ d hd _ C Q hQ _ t q n x
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨A, rfl⟩ := GlobalSynthesis.componentOrbitPoint_surjective a ha mu t x
  rw [WeylSectionComparisonData.orbitPointComparison_representative t C q n A]
  obtain ⟨-, Ds, -, -, xs, -, hc, he⟩ := hspecial
  have hh : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν
      (K : Subgroup (rationalPoints G)) := he ▸ hc
  have hW := hh.2.2.1
  have hF := hh.2.2.2
  have hnK : (n.val : rationalPoints G) ∈ K := hd t.1 ▸ n.property.1
  have hgK : (n.val : rationalPoints G) ∈ (Q t).compact := by
    rw [hQ t]
    exact hnK
  have hcent := WeylOrbits.conjugateAnchor_eq (C.centralizer_le t.1) (d t.1).compact n
    (C.presentation t.1).hom (C.presentation t.1).levi_eq
  have hM : Dynamic.centralizer (C.presentation (C.target t q n).1).hom =
      Dynamic.centralizer ((C.presentation t.1).hom ≫
        (G.innerIso (n.val : rationalPoints G)).hom) :=
    (C.presentation q).levi_eq.trans hcent.symm
  have hs : StandardIntertwining.CommonLeviSplitting.IsCommonLeviSplitting (Q t).compact
      ((C.presentation t.1).hom ≫ (G.innerIso (n.val : rationalPoints G)).hom)
      (C.presentation (C.target t q n).1).hom := by
    rw [hQ t]
    exact SourceConstants.isCommonLeviSplitting_of_conjugate_centralizer hSplit hG hi hν K hW hF
      n.val (C.presentation t.1).cocharacter (C.presentation (C.target t q n).1).cocharacter hM
  have hconst : plancherelDensityConstant i (C.presentation (C.target t q n).1).cocharacter
        (Q (C.target t q n)).compact (Q (C.target t q n)).isCompact =
      plancherelDensityConstant i (C.presentation t.1).cocharacter (Q t).compact
        (Q t).isCompact :=
    (SourceConstants.plancherelDensityConstant_congr (i := i) _ (hQ _) _ hK).trans
      ((SourceConstants.plancherelDensityConstant_eq_of_conjugate_centralizer hG hi hν K hK hW hF
        n.val hnK (C.presentation t.1).cocharacter (C.presentation (C.target t q n).1).cocharacter
        hM).trans (SourceConstants.plancherelDensityConstant_congr (i := i) _ (hQ t) _ hK).symm)
  have hsqA : IsSquareIntegrableModCentralSubgroup ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) A.val.obj.representation
      (mu t.1) :=
    unitaryOrbitRepresentative_isDiscreteSeries (chosenLeviModel t.1).normCharacters
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
      ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
        t.2) A
  obtain ⟨Pt⟩ : Nonempty (OppositeScalarData (C.presentation t.1).hom (Q t).reflection
      (Q t).centralCharacters hG (Q t).compact (Q t).isCompact (Q t).factorization
      (Q t).oppositeFactorization
      (SmoothRep.pullback (C.presentation t.1).literalLeviHomeomorph A.val.obj)) :=
    OppositeScalarData.nonempty_pullback (Q t).reflection (Q t).centralCharacters
      (Q t).isCompact (Q t).factorization (Q t).oppositeFactorization
      (C.presentation t.1).literalLeviHomeomorph A.val.obj A.val.property.1
      ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsqA
  obtain ⟨Pq⟩ : Nonempty (OppositeScalarData (C.presentation (C.target t q n).1).hom
      (Q (C.target t q n)).reflection (Q (C.target t q n)).centralCharacters hG
      (Q (C.target t q n)).compact (Q (C.target t q n)).isCompact
      (Q (C.target t q n)).factorization (Q (C.target t q n)).oppositeFactorization
      (changeRepresentation ((C.presentation t.1).hom ≫
          (G.innerIso (n.val : rationalPoints G)).hom)
        (C.presentation (C.target t q n).1).hom hM
        (conjugateRepresentation (C.presentation t.1).hom (n.val : rationalPoints G)
          (SmoothRep.pullback (C.presentation t.1).literalLeviHomeomorph A.val.obj)))) :=
    OppositeScalarData.nonempty_pullback (Q (C.target t q n)).reflection
      (Q (C.target t q n)).centralCharacters (Q (C.target t q n)).isCompact
      (Q (C.target t q n)).factorization (Q (C.target t q n)).oppositeFactorization
      ((leviChange _ _ hM).symm.trans ((leviConjugation (C.presentation t.1).hom
        (n.val : rationalPoints G)).symm.trans (C.presentation t.1).literalLeviHomeomorph))
      A.val.obj A.val.property.1
      ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsqA
  have hpt : ∀ h, WeylOrbits.leviPullback (C.centralizer_le t.1) (d t.1).compact n
      ((C.presentation (C.target t q n).1).literalLeviHomeomorph h) =
      (C.presentation t.1).literalLeviHomeomorph ((leviConjugation (C.presentation t.1).hom
        (n.val : rationalPoints G)).symm ((leviChange _ _ hM).symm h)) := by
    intro h
    apply Subtype.ext
    have h1 := congrArg Subtype.val ((leviConjugation (C.presentation t.1).hom
      (n.val : rationalPoints G)).apply_symm_apply ((leviChange _ _ hM).symm h))
    have h2 := congrArg Subtype.val ((leviChange _ _ hM).apply_symm_apply h)
    rw [leviConjugation_apply_coe] at h1
    rw [leviChange_apply_coe] at h2
    change (n.val : rationalPoints G)⁻¹ * (h : rationalPoints G) * (n.val : rationalPoints G) =
      (((leviConjugation (C.presentation t.1).hom (n.val : rationalPoints G)).symm
        ((leviChange _ _ hM).symm h) : DynamicOppositeStandardIntertwining.levi _) :
          rationalPoints G)
    rw [← h2, ← h1]
    group
  let bq : (SmoothRep.pullback (C.presentation (C.target t q n).1).literalLeviHomeomorph
      (C.representative t q n A).val.obj).representation.Equiv
      (changeRepresentation ((C.presentation t.1).hom ≫
          (G.innerIso (n.val : rationalPoints G)).hom)
        (C.presentation (C.target t q n).1).hom hM
        (conjugateRepresentation (C.presentation t.1).hom (n.val : rationalPoints G)
          (SmoothRep.pullback (C.presentation t.1).literalLeviHomeomorph
            A.val.obj))).representation :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ A.val.obj) fun h => by
      change A.val.obj.representation (WeylOrbits.leviPullback (C.centralizer_le t.1)
          (d t.1).compact n ((C.presentation (C.target t q n).1).literalLeviHomeomorph h)) =
        A.val.obj.representation ((C.presentation t.1).literalLeviHomeomorph
          ((leviConjugation (C.presentation t.1).hom (n.val : rationalPoints G)).symm
            ((leviChange _ _ hM).symm h)))
      rw [hpt]
  obtain ⟨hregt, hdt⟩ := SourceForm.orbitDensity_representative hG (chosenLeviModel t.1)
    (C.presentation t.1) (a t.1) (ha t.1) (mu t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    (Q t) A _ (Representation.Equiv.refl _) Pt
  obtain ⟨hregq, hdq⟩ := SourceForm.orbitDensity_representative hG
    (chosenLeviModel (C.target t q n).1) (C.presentation (C.target t q n).1)
    (a (C.target t q n).1) (ha (C.target t q n).1) (mu (C.target t q n).1)
    (orbitRepresentative (chosenLeviModel (C.target t q n).1) (a (C.target t q n).1)
      (ha (C.target t q n).1) (mu (C.target t q n).1) (C.target t q n).2)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel (C.target t q n).1)
      (a (C.target t q n).1) (ha (C.target t q n).1) (mu (C.target t q n).1) (C.target t q n).2)
    (Q (C.target t q n)) (C.representative t q n A) _ bq Pq
  obtain ⟨_hreg, hval⟩ := rationalUnitaryValue_conjugate_change hIV (C.presentation t.1).hom
    (C.presentation (C.target t q n).1).hom (Q t).reflection (Q t).centralCharacters hG
    (n.val : rationalPoints G) hM (Q t).compact (Q (C.target t q n)).compact (Q t).isCompact
    (Q (C.target t q n)).isCompact ((hQ _).trans (hQ t).symm) hgK hs (Q t).factorization
    (Q t).oppositeFactorization (Q (C.target t q n)).factorization
    (Q (C.target t q n)).oppositeFactorization (C.presentation t.1).literalLeviHomeomorph
    A.val.obj A.val.property.1 ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsqA Pt Pq hregt
  refine hdq.trans (Eq.trans ?_ hdt.symm)
  rw [hconst, hval]

end Langlands.HarishChandraSchwartz
