import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionThetaFactor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorParameterComparison
import Langlands.Representation.Plancherel.CoefficientTensorPullback
import Langlands.Representation.Plancherel.StandardIntertwiningNonvanishing

/-! # Changing the base cocharacter of a pair integral

The pair integrals `pairFamily χ … ψ … ψ' …` from `P_G(ψ)` to `P_G(ψ')` are written with the
Levi subgroup `levi χ` of a base cocharacter `χ`. Two bases `χ₀`, `χ₁` with the centralizer of
`ψ` give literally equal Levi subgroups, and the two pair integrals then correspond to each other
along a linear map of the coefficients that intertwines the two actions. The last section applies
this to the reverse integral of the positive factor of the c-family on the smooth dual, which is
moved from the base `ψ₊` of the positive factor to the base `ψ₋` of the negative factor. -/

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.StandardIntertwining

open Aubert.General Induction

section LeviEq

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] {P M₀ M₁ U : Subgroup H} (h : M₀ = M₁)
  (h₀ : IsSemidirectDecomposition P M₀ U) (h₁ : IsSemidirectDecomposition P M₁ U)
  (hU : IsClosed (U : Set H))
  {A₀ : SmoothRep.{0, u, uV} ℂ M₀} {A₁ : SmoothRep.{0, u, uW} ℂ M₁} (e : A₀ →ₗ[ℂ] A₁)
  (he : ∀ (m : M₀) (v : A₀),
    e (A₀.representation m v) = A₁.representation ⟨m, h ▸ m.2⟩ (e v))

include he in
/-- A linear map that intertwines representations of two literally equal Levi subgroups also
intertwines their Levi-inflated inducing actions of `P`, normalized by the half modulus. -/
theorem leviInflatedInducingRepresentation_apply_of_levi_eq (p : P) (v : A₀) :
    e (leviInflatedInducingRepresentation h₀ hU A₀ p v) =
      leviInflatedInducingRepresentation h₁ hU A₁ p (e v) := by
  subst h
  change e (((HaarModulus.closedHalfCharacter U hU M₀ h₀.levi_le_normalizer
      (h₀.projection p) : ℂˣ) : ℂ) • A₀.representation (h₀.projection p) v) =
    ((HaarModulus.closedHalfCharacter U hU M₀ h₀.levi_le_normalizer
      (h₀.projection p) : ℂˣ) : ℂ) • A₁.representation (h₀.projection p) (e v)
  rw [map_smul, he]

include he in
/-- Such a linear map carries vectors fixed by a subgroup of `P` for the first inflated action to
vectors fixed for the second. -/
theorem mem_fixedVectors_of_levi_eq (S : Subgroup P) {v : A₀}
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ hU A₀) S) :
    e v ∈ fixedVectors (leviInflatedInducingRepresentation h₁ hU A₁) S := by
  rw [fixedVectors, Representation.mem_invariants] at hv ⊢
  intro s
  exact (leviInflatedInducingRepresentation_apply_of_levi_eq h h₀ h₁ hU e he s v).symm.trans
    (congrArg e (hv s))

include he in
/-- **Full domains along an equality of Levi subgroups.** A bijective linear map that intertwines
representations of two literally equal Levi subgroups carries full convergence of the standard
integral for the first representation to full convergence for the second. -/
theorem domain_eq_top_of_levi_eq (U' : Subgroup H)
    [MeasurableSpace (QuotientSpace (U := U) U')] (qν : Measure (QuotientSpace (U := U) U'))
    (hbij : Function.Bijective e) (hfull : domain h₀ hU U' A₀ qν = ⊤) :
    domain h₁ hU U' A₁ qν = ⊤ := by
  subst h
  exact domain_eq_top_of_equiv h₀ hU U' qν
    (Representation.Equiv.mk (LinearEquiv.ofBijective e hbij)
      fun m => LinearMap.ext fun v => he m v) hfull

include he in
/-- **Test vectors along an equality of Levi subgroups.** The test vectors supported on `P Q` with
values `v` and `e v` at `1` correspond to each other under `e` at every point. -/
theorem sourceTestVector_eval_of_levi_eq (Q : OpenSubgroup H) (hQ : IsCompact (Q : Set H))
    (v : A₀) (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ hU A₀)
      (conjOpenSubgroup P Q 1).toSubgroup)
    (hv' : e v ∈ fixedVectors (leviInflatedInducingRepresentation h₁ hU A₁)
      (conjOpenSubgroup P Q 1).toSubgroup) (g : H) :
    e (eval P (leviInflatedInducingRepresentation h₀ hU A₀)
        (sourceTestVector h₀ hU A₀ Q hQ v hv) g) =
      eval P (leviInflatedInducingRepresentation h₁ hU A₁)
        (sourceTestVector h₁ hU A₁ Q hQ (e v) hv') g := by
  by_cases hg : ∃ p ∈ P, ∃ k ∈ Q, g = p * k
  · obtain ⟨p, hp, k, hk, rfl⟩ := hg
    rw [sourceTestVector_eval_mul h₀ hU A₀ Q hQ v hv ⟨p, hp⟩ ⟨k, hk⟩,
      sourceTestVector_eval_mul h₁ hU A₁ Q hQ (e v) hv' ⟨p, hp⟩ ⟨k, hk⟩]
    exact leviInflatedInducingRepresentation_apply_of_levi_eq h h₀ h₁ hU e he ⟨p, hp⟩ v
  · rw [sourceTestVector_eval_eq_zero h₀ hU A₀ Q hQ v hv g hg,
      sourceTestVector_eval_eq_zero h₁ hU A₁ Q hQ (e v) hv' g hg, map_zero]

end LeviEq

end Langlands.Plancherel.StandardIntertwining

namespace Langlands.Plancherel.DynamicCommonLeviComposition

open Aubert.General Induction StandardIntertwining DynamicOppositeStandardIntertwining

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
  DynamicOppositeCanonicalScalar.centralizerFiniteType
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
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ₀ χ₁ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ₀ : Dynamic.centralizer ψ = Dynamic.centralizer χ₀)
  (hψ₀' : Dynamic.centralizer ψ' = Dynamic.centralizer χ₀)
  (hψ₁ : Dynamic.centralizer ψ = Dynamic.centralizer χ₁)
  (hψ₁' : Dynamic.centralizer ψ' = Dynamic.centralizer χ₁)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
include hψ₀ hψ₁ in
/-- Two cocharacters with the centralizer of a common `ψ` have literally equal Levi subgroups. -/
theorem levi_eq_of_centralizer_eq : levi χ₀ = levi χ₁ :=
  congrArg (fun S : SubgroupFunctor G => S.carrier (Over.mk (𝟙 _))) (hψ₀.symm.trans hψ₁)

set_option hygiene false in
local notation "hM" => levi_eq_of_centralizer_eq χ₀ χ₁ ψ hψ₀ hψ₁

variable (A₀ : SmoothRep.{0, u, uV} ℂ (levi χ₀)) (A₁ : SmoothRep.{0, u, uW} ℂ (levi χ₁))
  (e : A₀ →ₗ[ℂ] A₁)
  (he : ∀ (m : levi χ₀) (v : A₀),
    e (A₀.representation m v) = A₁.representation ⟨m, hM ▸ m.2⟩ (e v))

include he in
/-- The intertwining property passes to the unramified twists by two parameters that induce the
same character of the common Levi subgroup. -/
theorem twistObject_apply_of_base_eq (z₀ : unramifiedCharacters (normCharacters χ₀))
    (z₁ : unramifiedCharacters (normCharacters χ₁))
    (hz : ∀ m : levi χ₀,
      (parameterTransport χ₀ z₀).val m = (parameterTransport χ₁ z₁).val ⟨m, hM ▸ m.2⟩)
    (m : levi χ₀) (v : A₀) :
    e ((ActualCommonLeviTensor.twistObject χ₀ z₀ A₀).representation m v) =
      (ActualCommonLeviTensor.twistObject χ₁ z₁ A₁).representation ⟨m, hM ▸ m.2⟩ (e v) := by
  change e (((parameterTransport χ₀ z₀).val m : ℂ) • A₀.representation m v) =
    ((parameterTransport χ₁ z₁).val ⟨m, hM ▸ m.2⟩ : ℂ) •
      A₁.representation ⟨m, hM ▸ m.2⟩ (e v)
  rw [map_smul, he m v, hz m]

include he in
/-- **Full domains in two bases.** If `e` is bijective and the parameters `z₀`, `z₁` induce the
same character of the common Levi subgroup, then whenever `z₀` lies in the full domain of the
pair integral from `P_G(ψ)` to `P_G(ψ')` on `A₀` in base `χ₀`, `z₁` lies in the full domain of
the pair integral between the same parabolics on `A₁` in base `χ₁`. -/
theorem mem_pairFullDomainRegion_of_base_eq (hbij : Function.Bijective e)
    {z₀ : unramifiedCharacters (normCharacters χ₀)}
    {z₁ : unramifiedCharacters (normCharacters χ₁)}
    (hz : ∀ m : levi χ₀,
      (parameterTransport χ₀ z₀).val m = (parameterTransport χ₁ z₁).val ⟨m, hM ▸ m.2⟩)
    (h₀ : z₀ ∈ pairFullDomainRegion χ₀ K hK ψ hψ₀ ψ' A₀) :
    z₁ ∈ pairFullDomainRegion χ₁ K hK ψ hψ₁ ψ' A₁ :=
  StandardIntertwining.domain_eq_top_of_levi_eq hM (commonDecomposition χ₀ ψ hψ₀)
    (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
    (A₀ := ActualCommonLeviTensor.twistObject χ₀ z₀ A₀)
    (A₁ := ActualCommonLeviTensor.twistObject χ₁ z₁ A₁) e
    (twistObject_apply_of_base_eq χ₀ χ₁ ψ hψ₀ hψ₁ A₀ A₁ e he z₀ z₁ hz) (radical ψ')
    (pairQuotientMeasure K hK ψ ψ') hbij h₀

include he in
/-- **Changing the base of a pair integral.** Let `χ₀` and `χ₁` be two cocharacters whose
centralizers equal those of `ψ` and `ψ'`, so that the pair integrals from `P(ψ)` to `P(ψ')` in
base `χ₀` and in base `χ₁` act on representations of the same subgroup `M = levi χ₀ = levi χ₁`
(two different subtypes). Let `e : A₀ → A₁` be a linear map that intertwines the two actions of
`M`, and let the parameters `z₀`, `z₁` induce the same character of `M`. Then sections with
`e ∘ f₀ = f₁` have integrals with the same relation. -/
theorem pairFamily_eval_of_base_eq
    (hδ₀ : SquaredModulusCompatibility (commonDecomposition χ₀ ψ hψ₀) (radical_isClosed ψ)
      (commonDecomposition χ₀ ψ' hψ₀') (radical_isClosed ψ'))
    (hδ₁ : SquaredModulusCompatibility (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
      (commonDecomposition χ₁ ψ' hψ₁') (radical_isClosed ψ'))
    (z₀ : pairFullDomainRegion χ₀ K hK ψ hψ₀ ψ' A₀)
    (z₁ : pairFullDomainRegion χ₁ K hK ψ hψ₁ ψ' A₁)
    (hz : ∀ m : levi χ₀,
      (parameterTransport χ₀ z₀.val).val m = (parameterTransport χ₁ z₁.val).val ⟨m, hM ▸ m.2⟩)
    (f₀ : UnramifiedLeviInduction (commonDecomposition χ₀ ψ hψ₀) (radical_isClosed ψ)
      (leviNormCharacters χ₀) (parameterTransport χ₀ z₀.val) A₀)
    (f₁ : UnramifiedLeviInduction (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
      (leviNormCharacters χ₁) (parameterTransport χ₁ z₁.val) A₁)
    (hf : ∀ g, e (eval (parabolic ψ) (leviInflatedInducingRepresentation
        (commonDecomposition χ₀ ψ hψ₀) (radical_isClosed ψ)
        (ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀)) f₀ g) =
      eval (parabolic ψ) (leviInflatedInducingRepresentation
        (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
        (ActualCommonLeviTensor.twistObject χ₁ z₁.val A₁)) f₁ g)
    (g : RationalPoint F G.X) :
    e (eval (parabolic ψ') (leviInflatedInducingRepresentation
        (commonDecomposition χ₀ ψ' hψ₀') (radical_isClosed ψ')
        (ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀))
      (pairFamily χ₀ K hK ψ hψ₀ ψ' hψ₀' hδ₀ A₀ z₀ f₀) g) =
    eval (parabolic ψ') (leviInflatedInducingRepresentation
        (commonDecomposition χ₁ ψ' hψ₁') (radical_isClosed ψ')
        (ActualCommonLeviTensor.twistObject χ₁ z₁.val A₁))
      (pairFamily χ₁ K hK ψ hψ₁ ψ' hψ₁' hδ₁ A₁ z₁ f₁) g :=
  StandardIntertwining.fullSourceIntertwiner_eval_of_levi_eq hM
    (commonDecomposition χ₀ ψ hψ₀) (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
    (commonDecomposition χ₀ ψ' hψ₀') (commonDecomposition χ₁ ψ' hψ₁') (radical_isClosed ψ')
    (pairQuotientMeasure K hK ψ ψ') (radicalHaar ψ' K hK) (pairIntersectionHaar K hK ψ ψ')
    (pairQuotientMeasure_isCompatible K hK ψ ψ') (levi_isClosed χ₀) (levi_isClosed χ₁)
    hδ₀ hδ₁ (ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀)
    (ActualCommonLeviTensor.twistObject χ₁ z₁.val A₁) e
    (twistObject_apply_of_base_eq χ₀ χ₁ ψ hψ₀ hψ₁ A₀ A₁ e he z₀.val z₁.val hz)
    z₀.property z₁.property f₀ f₁ hf g

include he in
/-- **Test vectors in two bases.** Under the hypotheses of `pairFamily_eval_of_base_eq`, the pair
integrals of the test vectors of `P_G(ψ)` on `Q` with values `x` and `e x` at `1` correspond to
each other under `e` at every point. -/
theorem pairFamily_sourceTestVector_eval_of_base_eq
    (hδ₀ : SquaredModulusCompatibility (commonDecomposition χ₀ ψ hψ₀) (radical_isClosed ψ)
      (commonDecomposition χ₀ ψ' hψ₀') (radical_isClosed ψ'))
    (hδ₁ : SquaredModulusCompatibility (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
      (commonDecomposition χ₁ ψ' hψ₁') (radical_isClosed ψ'))
    (z₀ : pairFullDomainRegion χ₀ K hK ψ hψ₀ ψ' A₀)
    (z₁ : pairFullDomainRegion χ₁ K hK ψ hψ₁ ψ' A₁)
    (hz : ∀ m : levi χ₀,
      (parameterTransport χ₀ z₀.val).val m = (parameterTransport χ₁ z₁.val).val ⟨m, hM ▸ m.2⟩)
    (Q : OpenSubgroup (RationalPoint F G.X)) (hQ : IsCompact (Q : Set (RationalPoint F G.X)))
    (x : A₀) (hx : x ∈ fixedVectors (leviInflatedInducingRepresentation
      (commonDecomposition χ₀ ψ hψ₀) (radical_isClosed ψ)
      (ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀)) (conjOpenSubgroup (parabolic ψ) Q 1).toSubgroup)
    (g : RationalPoint F G.X) :
    e (eval (parabolic ψ') (leviInflatedInducingRepresentation
        (commonDecomposition χ₀ ψ' hψ₀') (radical_isClosed ψ')
        (ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀))
      (pairFamily χ₀ K hK ψ hψ₀ ψ' hψ₀' hδ₀ A₀ z₀
        (sourceTestVector (commonDecomposition χ₀ ψ hψ₀) (radical_isClosed ψ)
          (ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀) Q hQ x hx)) g) =
    eval (parabolic ψ') (leviInflatedInducingRepresentation
        (commonDecomposition χ₁ ψ' hψ₁') (radical_isClosed ψ')
        (ActualCommonLeviTensor.twistObject χ₁ z₁.val A₁))
      (pairFamily χ₁ K hK ψ hψ₁ ψ' hψ₁' hδ₁ A₁ z₁
        (sourceTestVector (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
          (ActualCommonLeviTensor.twistObject χ₁ z₁.val A₁) Q hQ (e x)
          (StandardIntertwining.mem_fixedVectors_of_levi_eq hM (commonDecomposition χ₀ ψ hψ₀)
            (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
            (A₀ := ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀)
            (A₁ := ActualCommonLeviTensor.twistObject χ₁ z₁.val A₁) e
            (twistObject_apply_of_base_eq χ₀ χ₁ ψ hψ₀ hψ₁ A₀ A₁ e he z₀.val z₁.val hz)
            (conjOpenSubgroup (parabolic ψ) Q 1).toSubgroup hx)))
      g :=
  pairFamily_eval_of_base_eq χ₀ χ₁ K hK ψ ψ' hψ₀ hψ₀' hψ₁ hψ₁' A₀ A₁ e he hδ₀ hδ₁ z₀ z₁ hz _ _
    (StandardIntertwining.sourceTestVector_eval_of_levi_eq hM (commonDecomposition χ₀ ψ hψ₀)
      (commonDecomposition χ₁ ψ hψ₁) (radical_isClosed ψ)
      (A₀ := ActualCommonLeviTensor.twistObject χ₀ z₀.val A₀)
      (A₁ := ActualCommonLeviTensor.twistObject χ₁ z₁.val A₁) e
      (twistObject_apply_of_base_eq χ₀ χ₁ ψ hψ₀ hψ₁ A₀ A₁ e he z₀.val z₁.val hz) Q hQ x hx _) g

end Langlands.Plancherel.DynamicCommonLeviComposition

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Langlands.Aubert.General Langlands.Plancherel
open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open Induction StandardIntertwining

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance factorBaseChangeAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance factorBaseChangeLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance factorBaseChangeLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance factorBaseChangeLeviFiniteType (J : Set (characterLattice T)) :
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
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ₊" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψ₋" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "a₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "a₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "c₊" => centralizer_auxiliary hG hi hν I I' hζ n hn ζ' a₊
set_option hygiene false in
local notation "c₋" => centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') a₋
set_option hygiene false in
local notation "hM" => levi_eq_of_centralizer_eq ψ₊ ψ₋ ψ₊ rfl (c₊.trans c₋.symm)
set_option hygiene false in
local notation "e₊" => conjugationEquiv (n : rationalPoints G)
  (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn ζ' a₊)
set_option hygiene false in
local notation "e₋" => conjugationEquiv (n : rationalPoints G)
  (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn (-ζ') a₋)
set_option hygiene false in
local notation "Č₊[" B "]" => (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B).contragredient
set_option hygiene false in
local notation "Č₋[" B "]" => conjugateRep hG hi hν I I' hζ n hn (-ζ') a₋ (B).contragredient

local instance factorBaseChangePointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "par₊" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "par₋" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm

/-- **The coefficient map of the dual factors.** The smooth dual of the conjugate `ⁿB` on the
Levi of `ψ₊` and the conjugate `ⁿ(B^∨)` on the Levi of `ψ₋` both consist of the smooth linear
functionals of `B`; this is the identity on functionals (`smoothDualPullbackEquiv`). -/
def dualConjugateLinearEquiv (B : SmoothRep.{0, u, uV} ℂ 𝐌) : Č₊[B] ≃ₗ[ℂ] Č₋[B] :=
  (Plancherel.smoothDualPullbackEquiv e₊ B).symm

/-- `dualConjugateLinearEquiv` keeps each functional. -/
theorem dualConjugateLinearEquiv_val (B : SmoothRep.{0, u, uV} ℂ 𝐌) (ℓ : Č₊[B]) :
    (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B ℓ : SmoothDual B.representation).val =
      (ℓ : SmoothDual (SmoothRep.pullback e₊ B).representation).val :=
  rfl

/-- `dualConjugateLinearEquiv` intertwines the actions of the common Levi subgroup of `ψ₊` and
`ψ₋`: both act on a functional through `x ↦ n⁻¹ x n` and the dual action of `B`. -/
theorem dualConjugateLinearEquiv_intertwines (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (m : DynamicOppositeStandardIntertwining.levi ψ₊) (ℓ : Č₊[B]) :
    dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B ((Č₊[B]).representation m ℓ) =
      (Č₋[B]).representation ⟨m, hM ▸ m.2⟩
        (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B ℓ) := by
  have hm : e₊ m⁻¹ = (e₋ ⟨m, hM ▸ m.2⟩)⁻¹ := by
    apply Subtype.ext
    simp only [conjugationEquiv_apply, InvMemClass.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact congrArg (fun x =>
    (ℓ : SmoothDual (SmoothRep.pullback e₊ B).representation).val (B.representation x v)) hm

include hG hi hν hζ hn hζ' in
/-- The characters of the inverse parameters on the two Levi subgroups agree: the hypothesis
`hz` of `pairFamily_eval_of_base_eq` for the dual factors. -/
theorem dualFactor_parameterTransport_eq (z : unramifiedCharacters ν₀)
    (m : DynamicOppositeStandardIntertwining.levi ψ₊) :
    (parameterTransport ψ₊ (par₊ z)⁻¹).val m =
      (parameterTransport ψ₋ (par₋ z⁻¹)).val ⟨m, hM ▸ m.2⟩ :=
  factorParameterTransport_inv_apply_eq_of_coe hG hi hν I I' hζ n hn ζ' (-ζ') a₊ a₋ z m
    ⟨m, hM ▸ m.2⟩ rfl

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))

include hG hi hν hζ hn hζ' in
/-- **Convergence of the reverse integral in the negative base.** If the reverse integral from
`P(ψ₊)` to `P(θ_s)` on the dual of `ⁿB` converges at `(par₊ z)⁻¹` in base `ψ₊`, then the same
integral on `ⁿ(B^∨)` converges at `par₋ z⁻¹` in base `ψ₋`. -/
theorem dualFactor_mem_pairFullDomainRegion (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (z : unramifiedCharacters ν₀)
    (h₀ : (par₊ z)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl θs Č₊[B]) :
    par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs Č₋[B] :=
  mem_pairFullDomainRegion_of_base_eq ψ₊ ψ₋ K hK ψ₊ θs rfl (c₊.trans c₋.symm) Č₊[B] Č₋[B]
    (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B).toLinearMap
    (dualConjugateLinearEquiv_intertwines hG hi hν I I' hζ n hn hζ' B)
    (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B).bijective
    (dualFactor_parameterTransport_eq hG hi hν I I' hζ n hn hζ' z) h₀

include hG hi hν hζ hn hζ' in
/-- **The reverse integral of the positive factor in the negative base.** Let `Ĵ₊` be the pair
integral from `P(ψ₊)` to `P(θ_s)` on the smooth dual of `ⁿB` at `(par₊ z)⁻¹` in base `ψ₊`, and
`Ĵ₋` the pair integral between the same parabolics on `ⁿ(B^∨)` at `par₋ z⁻¹` in base `ψ₋`. The
test vectors of `P(ψ₊)` on `Q` with the same functional `x̌` as value at `1` have integrals that
are equal as functionals of `B` at every point. -/
theorem dualFactor_pairFamily_sourceTestVector_eval (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (hδ₀ : StandardIntertwining.SquaredModulusCompatibility (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊) (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs))
    (hδ₁ : StandardIntertwining.SquaredModulusCompatibility
      (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
      (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs))
    (z : unramifiedCharacters ν₀)
    (h₀ : (par₊ z)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl θs Č₊[B])
    (h₁ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs Č₋[B])
    (Q : OpenSubgroup (rationalPoints G)) (hQ : IsCompact (Q : Set (rationalPoints G)))
    (x : Č₊[B]) (hx : x ∈ fixedVectors (leviInflatedInducingRepresentation
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
      (ActualCommonLeviTensor.twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]))
      (conjOpenSubgroup (parabolic ψ₊) Q 1).toSubgroup)
    (g : rationalPoints G) :
    dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B
      (eval (parabolic θs) (leviInflatedInducingRepresentation
        (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
        (ActualCommonLeviTensor.twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]))
      (pairFamily ψ₊ K hK ψ₊ rfl θs c₊.symm hδ₀ Č₊[B] ⟨_, h₀⟩
        (sourceTestVector (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
          (ActualCommonLeviTensor.twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]) Q hQ x hx)) g) =
    eval (parabolic θs) (leviInflatedInducingRepresentation
        (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs)
        (ActualCommonLeviTensor.twistObject ψ₋ (par₋ z⁻¹) Č₋[B]))
      (pairFamily ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs c₋.symm hδ₁ Č₋[B] ⟨_, h₁⟩
        (sourceTestVector (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
          (ActualCommonLeviTensor.twistObject ψ₋ (par₋ z⁻¹) Č₋[B]) Q hQ
          (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B x)
          (StandardIntertwining.mem_fixedVectors_of_levi_eq hM
            (commonDecomposition ψ₊ ψ₊ rfl) (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
            (radical_isClosed ψ₊)
            (A₀ := ActualCommonLeviTensor.twistObject ψ₊ (par₊ z)⁻¹ Č₊[B])
            (A₁ := ActualCommonLeviTensor.twistObject ψ₋ (par₋ z⁻¹) Č₋[B])
            (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B).toLinearMap
            (twistObject_apply_of_base_eq ψ₊ ψ₋ ψ₊ rfl (c₊.trans c₋.symm) Č₊[B] Č₋[B]
              (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B).toLinearMap
              (dualConjugateLinearEquiv_intertwines hG hi hν I I' hζ n hn hζ' B)
              (par₊ z)⁻¹ (par₋ z⁻¹) (dualFactor_parameterTransport_eq hG hi hν I I' hζ n hn hζ' z))
            (conjOpenSubgroup (parabolic ψ₊) Q 1).toSubgroup hx))) g :=
  pairFamily_sourceTestVector_eval_of_base_eq ψ₊ ψ₋ K hK ψ₊ θs rfl c₊.symm (c₊.trans c₋.symm)
    c₋.symm Č₊[B] Č₋[B] (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B).toLinearMap
    (dualConjugateLinearEquiv_intertwines hG hi hν I I' hζ n hn hζ' B) hδ₀ hδ₁ ⟨_, h₀⟩ ⟨_, h₁⟩
    (dualFactor_parameterTransport_eq hG hi hν I I' hζ n hn hζ' z) Q hQ x hx g

include hG hi in
/-- **Composition through `s·P` in the negative base** (Waldspurger IV.1 (12) for the triple
`P_s, s·P, P̃_s`, written with the Levi of `ψ₋`). If `K` splits along `(ψ₊, θ_s)` and along
`(θ_s, ψ₋)`, then at every parameter of the Levi of `ψ₋` in the full domains of the three
integrals, `J_{P̃_s|P_s} = J_{P̃_s|s·P} J_{s·P|P_s}` on the `P_s`-normalized induction of every
smooth representation of the Levi of `ψ₋`. -/
theorem negativeBase_pairFamily_comp [Smooth G.X.hom]
    (hK₁₀ : StandardIntertwining.CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : StandardIntertwining.CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hδ₁₀ : StandardIntertwining.SquaredModulusCompatibility
      (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
      (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs))
    (hδ₂₁ : StandardIntertwining.SquaredModulusCompatibility (commonDecomposition ψ₋ θs c₋.symm)
      (radical_isClosed θs) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋))
    (hδ₂₀ : StandardIntertwining.SquaredModulusCompatibility
      (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
      (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋))
    (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi ψ₋))
    (z : unramifiedCharacters (normCharacters ψ₋))
    (hz₁₀ : z ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs A)
    (hz₂₁ : z ∈ pairFullDomainRegion ψ₋ K hK θs c₋.symm ψ₋ A)
    (hz₂₀ : z ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ A)
    (f : UnramifiedLeviInduction (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
      (radical_isClosed ψ₊) (leviNormCharacters ψ₋) (parameterTransport ψ₋ z) A) :
    pairFamily ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ rfl hδ₂₀ A ⟨z, hz₂₀⟩ f =
      pairFamily ψ₋ K hK θs c₋.symm ψ₋ rfl hδ₂₁ A ⟨z, hz₂₁⟩
        (pairFamily ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs c₋.symm hδ₁₀ A ⟨z, hz₁₀⟩ f) :=
  conditionalDynamicCommonLeviComposition distanceAdditiveRadicalFactorization hG ψ₋ K hK
    ψ₊ θs ψ₋ (c₊.trans c₋.symm) c₋.symm rfl
    (isDistanceAdditive_auxiliary i hG hi ζ' (conjugatedCocharacter i ζ n)) hK₁₀ hK₂₁
    hδ₁₀ hδ₂₁ hδ₂₀ A z hz₁₀ hz₂₁ hz₂₀ f

end Langlands.HarishChandraSchwartz.WeakExpansion
