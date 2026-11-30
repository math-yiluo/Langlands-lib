import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionJointDomainProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCAuxiliaryDistance
import Langlands.Representation.Plancherel.DynamicCommonLeviCompositionProof
import Langlands.Representation.Plancherel.DynamicCommonLeviFactorizationProof

/-! # The factors of the c-family as standard integrals on the Levi of `θ_s`

The two factors `J_{P_s|s·P}` and `J_{P̃_s|s·P}` of the c-family (Waldspurger 2003, V.1) act on
representations of the Levi of an auxiliary cocharacter `ψ_α`, which is literally the Levi of
`θ_s`. This module identifies each factor with the pair integral `pairFamily` in base `θ_s`
(`factorIntertwiner_eval_eq_pairFamily`) and proves the composition
`J_{P̃_s|P_s} = J_{P̃_s|s·P} J_{s·P|P_s}` in that base (`thetaPairFamily_comp`, IV.1 (12)). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

universe u uV uW

namespace Langlands.Plancherel.StandardIntertwining

open Induction

/-- **The full-source standard integral for two literally equal Levi subgroups.** Let `P` and
`P'` have two semidirect decompositions each, with the same radicals and Levi subgroups
`M₀ = M₁`. A linear map `e` between representations of `M₀` and `M₁` that intertwines the two
actions along the equality carries every pair of source functions with `e ∘ f₀ = f₁` to a pair
of outputs of the two full-source standard integrals with the same relation. -/
theorem fullSourceIntertwiner_eval_of_levi_eq {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H]
    {P P' M₀ M₁ U U' : Subgroup H} (h : M₀ = M₁)
    (h₀ : IsSemidirectDecomposition P M₀ U) (h₁ : IsSemidirectDecomposition P M₁ U)
    (hU : IsClosed (U : Set H))
    (h₀' : IsSemidirectDecomposition P' M₀ U') (h₁' : IsSemidirectDecomposition P' M₁ U')
    (hU' : IsClosed (U' : Set H))
    [MeasurableSpace U'] [BorelSpace U']
    [MeasurableSpace (U.subgroupOf U')] [BorelSpace (U.subgroupOf U')]
    [MeasurableSpace (QuotientSpace (U := U) U')] [BorelSpace (QuotientSpace (U := U) U')]
    (qν : Measure (QuotientSpace (U := U) U')) (μU' : Measure U')
    (μI : Measure (U.subgroupOf U'))
    [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
    [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
    (hqν : QuotientIntegration.IsCompatible (U.subgroupOf U') μU' μI qν)
    (hM₀ : IsClosed (M₀ : Set H)) (hM₁ : IsClosed (M₁ : Set H))
    (hsq₀ : SquaredModulusCompatibility h₀ hU h₀' hU')
    (hsq₁ : SquaredModulusCompatibility h₁ hU h₁' hU')
    (A₀ : SmoothRep.{0, u, uV} ℂ M₀) (A₁ : SmoothRep.{0, u, uW} ℂ M₁) (e : A₀ →ₗ[ℂ] A₁)
    (he : ∀ (m : M₀) (v : A₀),
      e (A₀.representation m v) = A₁.representation ⟨m, h ▸ m.2⟩ (e v))
    (hfull₀ : domain h₀ hU U' A₀ qν = ⊤) (hfull₁ : domain h₁ hU U' A₁ qν = ⊤)
    (f₀ : (DynamicNormalization.leviTwistedInductionFunctor h₀ hU).obj A₀)
    (f₁ : (DynamicNormalization.leviTwistedInductionFunctor h₁ hU).obj A₁)
    (hf : ∀ g, e (eval P (leviInflatedInducingRepresentation h₀ hU A₀) f₀ g) =
      eval P (leviInflatedInducingRepresentation h₁ hU A₁) f₁ g) (g : H) :
    e (eval P' (leviInflatedInducingRepresentation h₀' hU' A₀)
        (fullSourceIntertwiner h₀ hU h₀' hU' A₀ qν μU' μI hqν hM₀ hsq₀ hfull₀ f₀) g) =
      eval P' (leviInflatedInducingRepresentation h₁' hU' A₁)
        (fullSourceIntertwiner h₁ hU h₁' hU' A₁ qν μU' μI hqν hM₁ hsq₁ hfull₁ f₁) g := by
  subst h
  let T : A₀.representation.IntertwiningMap A₁.representation :=
    { toLinearMap := e
      isIntertwining' := fun m => LinearMap.ext fun v => he m v }
  have hf₁ : f₁ = inducedMap h₀ hU T f₀ := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (hf x).symm
  subst hf₁
  have hnat := congrArg (fun Φ => eval P' (leviInflatedInducingRepresentation h₀' hU' A₁)
      (Φ f₀) g)
    (fullSourceIntertwiner_natural h₀ hU h₀' hU' qν μU' μI hqν hM₀ hsq₀ hfull₀ hfull₁ T)
  exact hnat.symm

end Langlands.Plancherel.StandardIntertwining

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance thetaFactorAmbientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance thetaFactorLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance thetaFactorLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance thetaFactorLeviFiniteType (J : Set (characterLattice T)) :
    LocallyOfFiniteType (Standard.leviScheme i ν J).X.hom :=
  leviScheme_locallyOfFiniteType i ν J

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
  cFamilyRadicalMeasurableSpace cFamilyRadicalBorelSpace cFamilyIntersectionMeasurableSpace
  cFamilyIntersectionBorelSpace cFamilyQuotientMeasurableSpace cFamilyQuotientBorelSpace

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I

section Factor

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hCST : CentralSplitTorusCharacterStatement.{u})

set_option hygiene false in
local notation "ψα" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "hψθ" => centralizer_auxiliary hG hi hν I I' hζ n hn α hα
set_option hygiene false in
local notation "Aₜ" => A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker νM z)
set_option hygiene false in
local notation "wₜ" => parameterTransport θs (thetaCharacterTransport hG hi hν I hζ n z)
set_option hygiene false in
local notation "Θₜ" => (thetaConjugateRep hG hi hν I hζ n A).twist (wₜ).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviNormCharacters θs) (wₜ))

/-- Convergence of one factor of the c-family at `A ⊗ z` places the transported parameter in the
full domain of the standard integral from `s·P = P(θ_s)` to `P(ψ_α)` on the conjugate of `A`. -/
theorem thetaCharacterTransport_mem_pairFullDomainRegion (A : SmoothRep.{0, u, uV} ℂ 𝐌)
    (z : unramifiedCharacters νM)
    (hB : FactorConverges hG hi hν I I' hζ n hn α hα K hK
      (conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ))) :
    thetaCharacterTransport hG hi hν I hζ n z ∈
      pairFullDomainRegion θs K hK θs rfl ψα (thetaConjugateRep hG hi hν I hζ n A) :=
  (StandardIntertwining.domain_eq_top_iff_equiv _ _ _ _
    (thetaConjugateTwistEquiv hG hi hν I hζ n A z)).mp
    ((factorConverges_iff hG hi hν I I' hζ n hn α hα K hK _).mp hB)

set_option linter.unusedVariables false in
/-- The identity of `A`, as a linear map from the conjugate of the twist on the Levi of `ψ_α` to
the twist of the conjugate on the Levi of `θ_s`. -/
def thetaFactorLinearMap (A : SmoothRep.{0, u, uV} ℂ 𝐌) (z : unramifiedCharacters νM) :
    (conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ)) →ₗ[ℂ] (Θₜ) :=
  (LinearEquiv.refl ℂ A).toLinearMap

/-- `thetaFactorLinearMap` is the identity of the space of `A`. -/
theorem thetaFactorLinearMap_apply (A : SmoothRep.{0, u, uV} ℂ 𝐌) (z : unramifiedCharacters νM)
    (v : A) : thetaFactorLinearMap hG hi hν I I' hζ n hn α hα A z v = v :=
  rfl

/-- `thetaFactorLinearMap` intertwines the conjugate of `A ⊗ z` on the Levi of `ψ_α` with the
twist of the conjugate of `A` by the transported parameter on the equal Levi of `θ_s`. -/
theorem thetaFactorLinearMap_intertwines (A : SmoothRep.{0, u, uV} ℂ 𝐌)
    (z : unramifiedCharacters νM) :
    ∀ (m : DynamicOppositeStandardIntertwining.levi ψα) (v : A),
      thetaFactorLinearMap hG hi hν I I' hζ n hn α hα A z
          ((conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ)).representation m v) =
        (Θₜ).representation
          ⟨m, (thetaLevi_eq_auxiliaryLevi hG hi hν I I' hζ n hn α hα).symm ▸ m.2⟩
          (thetaFactorLinearMap hG hi hν I I' hζ n hn α hα A z v) := by
  intro m v
  have hm : (thetaLeviConjugation hG hi hν I hζ n).symm
      ⟨m, (thetaLevi_eq_auxiliaryLevi hG hi hν I I' hζ n hn α hα).symm ▸ m.2⟩ =
      Aubert.General.conjugationEquiv (n : rationalPoints G)
        (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn α hα) m := by
    apply Subtype.ext
    rw [thetaLeviConjugation_symm_apply_coe, Aubert.General.conjugationEquiv_apply]
  change (z.val (Aubert.General.conjugationEquiv (n : rationalPoints G)
        (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn α hα) m) : ℂ) •
      A.representation (Aubert.General.conjugationEquiv (n : rationalPoints G)
        (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn α hα) m) v =
    ((parameterTransport θs (thetaCharacterTransport hG hi hν I hζ n z)).val
        ⟨m, (thetaLevi_eq_auxiliaryLevi hG hi hν I I' hζ n hn α hα).symm ▸ m.2⟩ : ℂ) •
      A.representation ((thetaLeviConjugation hG hi hν I hζ n).symm
        ⟨m, (thetaLevi_eq_auxiliaryLevi hG hi hν I I' hζ n hn α hα).symm ▸ m.2⟩) v
  rw [parameterTransport_thetaCharacterTransport, hm]

/-- **One factor of the c-family is a pair integral on the Levi of `θ_s`.** The standard integral
`J_{P_α|s·P}` of the c-family at the conjugate of `A ⊗ z`, written on the Levi of `ψ_α`, has the
same values as the pair integral from `P(θ_s)` to `P(ψ_α)` on the Levi of `θ_s`, at the transported
parameter, on the conjugate of `A`: inputs with the same values give outputs with the same
values. Both carriers are the space of `A`, and `thetaFactorLinearMap` is its identity. -/
theorem factorIntertwiner_eval_eq_pairFamily (A : SmoothRep.{0, u, uV} ℂ 𝐌)
    (z : unramifiedCharacters νM)
    (hB : FactorConverges hG hi hν I I' hζ n hn α hα K hK
      (conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ)))
    (hδ : StandardIntertwining.SquaredModulusCompatibility (commonDecomposition θs θs rfl) (radical_isClosed θs)
      (commonDecomposition θs ψα hψθ) (radical_isClosed ψα))
    (f₀ : (DynamicNormalization.leviTwistedInductionFunctor (commonDecomposition ψα θs hθψ)
      (radical_isClosed θs)).obj (conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ)))
    (f₁ : (DynamicNormalization.leviTwistedInductionFunctor (commonDecomposition θs θs rfl)
      (radical_isClosed θs)).obj (Θₜ))
    (hf : ∀ g, thetaFactorLinearMap hG hi hν I I' hζ n hn α hα A z
      (eval (parabolic θs) (leviInflatedInducingRepresentation
        (commonDecomposition ψα θs hθψ) (radical_isClosed θs)
        (conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ))) f₀ g) =
      eval (parabolic θs) (leviInflatedInducingRepresentation
        (commonDecomposition θs θs rfl) (radical_isClosed θs) (Θₜ)) f₁ g)
    (g : rationalPoints G) :
    thetaFactorLinearMap hG hi hν I I' hζ n hn α hα A z
     (eval (parabolic ψα) (leviInflatedInducingRepresentation
        (commonDecomposition ψα ψα rfl) (radical_isClosed ψα)
        (conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ)))
      (factorIntertwiner hG hi hν I I' hζ n hn α hα K hK hCST _ hB f₀) g) =
    eval (parabolic ψα) (leviInflatedInducingRepresentation
        (commonDecomposition θs ψα hψθ) (radical_isClosed ψα) (Θₜ))
      (pairFamily θs K hK θs rfl ψα hψθ hδ (thetaConjugateRep hG hi hν I hζ n A)
        ⟨_, thetaCharacterTransport_mem_pairFullDomainRegion hG hi hν I I' hζ n hn α hα K hK A z
          hB⟩ f₁) g :=
  StandardIntertwining.fullSourceIntertwiner_eval_of_levi_eq
    (thetaLevi_eq_auxiliaryLevi hG hi hν I I' hζ n hn α hα).symm
    (commonDecomposition ψα θs hθψ) (commonDecomposition θs θs rfl) (radical_isClosed θs)
    (commonDecomposition ψα ψα rfl) (commonDecomposition θs ψα hψθ) (radical_isClosed ψα)
    (pairQuotientMeasure K hK θs ψα) (radicalHaar ψα K hK) (pairIntersectionHaar K hK θs ψα)
    (pairQuotientMeasure_isCompatible K hK θs ψα) (levi_isClosed ψα) (levi_isClosed θs)
    (squaredModulus_of_centralSplitTorusCharacter ψα i (conjugatedCocharacter i ζ n) hθψ
      (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) rfl hCST hG hi) hδ
    (conjugateRep hG hi hν I I' hζ n hn α hα (Aₜ)) (Θₜ)
    (thetaFactorLinearMap hG hi hν I I' hζ n hn α hα A z)
    (thetaFactorLinearMap_intertwines hG hi hν I I' hζ n hn α hα A z) hB
    (thetaCharacterTransport_mem_pairFullDomainRegion hG hi hν I I' hζ n hn α hα K hK A z hB)
    f₀ f₁ hf g

end Factor

section Composition

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))

set_option hygiene false in
local notation "ψ₊" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψ₋" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "h₊" => centralizer_auxiliary hG hi hν I I' hζ n hn ζ'
  (outerCentralizer_pos hG hi hν I' hζ')
set_option hygiene false in
local notation "h₋" => centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ')
  (outerCentralizer_neg hG hi hν I' hζ')

/-- **Composition through `s·P` on the Levi of `θ_s`** (Waldspurger IV.1 (12) for the triple
`P_s, s·P, P̃_s`). Let `P_s = P(ψ₊)` and `P̃_s = P(ψ₋)` be the parabolics of the two factors of
the c-family, written with the common Levi `Z_G(θ_s)`, and `s·P = P(θ_s)`. If the compact open
subgroup `K` splits along `(ψ₊, θ_s)` and along `(θ_s, ψ₋)`, then at every unramified parameter
in the full domains of the three standard integrals `J_{P̃_s|P_s} = J_{P̃_s|s·P} J_{s·P|P_s}` on
the `P_s`-normalized induction of every smooth representation of `Z_G(θ_s)(F)`. -/
theorem thetaPairFamily_comp [Smooth G.X.hom]
    (hK₁₀ : StandardIntertwining.CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : StandardIntertwining.CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hδ₁₀ : StandardIntertwining.SquaredModulusCompatibility (commonDecomposition θs ψ₊ h₊)
      (radical_isClosed ψ₊) (commonDecomposition θs θs rfl) (radical_isClosed θs))
    (hδ₂₁ : StandardIntertwining.SquaredModulusCompatibility (commonDecomposition θs θs rfl)
      (radical_isClosed θs) (commonDecomposition θs ψ₋ h₋) (radical_isClosed ψ₋))
    (hδ₂₀ : StandardIntertwining.SquaredModulusCompatibility (commonDecomposition θs ψ₊ h₊)
      (radical_isClosed ψ₊) (commonDecomposition θs ψ₋ h₋) (radical_isClosed ψ₋))
    (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi θs))
    (z : unramifiedCharacters (normCharacters θs))
    (hz₁₀ : z ∈ pairFullDomainRegion θs K hK ψ₊ h₊ θs A)
    (hz₂₁ : z ∈ pairFullDomainRegion θs K hK θs rfl ψ₋ A)
    (hz₂₀ : z ∈ pairFullDomainRegion θs K hK ψ₊ h₊ ψ₋ A)
    (f : UnramifiedLeviInduction (commonDecomposition θs ψ₊ h₊) (radical_isClosed ψ₊)
      (leviNormCharacters θs) (parameterTransport θs z) A) :
    pairFamily θs K hK ψ₊ h₊ ψ₋ h₋ hδ₂₀ A ⟨z, hz₂₀⟩ f =
      pairFamily θs K hK θs rfl ψ₋ h₋ hδ₂₁ A ⟨z, hz₂₁⟩
        (pairFamily θs K hK ψ₊ h₊ θs rfl hδ₁₀ A ⟨z, hz₁₀⟩ f) :=
  conditionalDynamicCommonLeviComposition distanceAdditiveRadicalFactorization hG θs K hK
    ψ₊ θs ψ₋ h₊ rfl h₋
    (isDistanceAdditive_auxiliary i hG hi ζ' (conjugatedCocharacter i ζ n)) hK₁₀ hK₂₁
    hδ₁₀ hδ₂₁ hδ₂₀ A z hz₁₀ hz₂₁ hz₂₀ f

end Composition

end Langlands.HarishChandraSchwartz.WeakExpansion
