# Exclusion from normalized induction by a projective restriction

Module
`Langlands.Representation.Aubert.General.ProjectiveRestrictionInductionExclusion`,
namespace `Langlands.Aubert.General`.

Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups. I*
(Ann. Sci. ÉNS 1977), 2.4 (a) and (d) (p.447), together give: a nonzero
cuspidal representation is not a subquotient of a representation induced from
a proper parabolic subgroup. Kaplan–Szpruch (2023, p.4368) use the same
statement for central extensions. In the literature the proof splits the
category of representations into a cuspidal part and its complement. The
theorem of this module replaces that splitting by a weaker, local hypothesis:
the restriction of the cuspidal representation to a subgroup `H` with
`G = P H` is projective. The formulation is derived; the argument is the
evaluation-at-the-identity argument behind the adjunction of Frobenius
reciprocity, and is described below.

## Statement

`not_isSubquotient_normalizedInduction_of_projective_restriction` works in a
locally compact non-archimedean topological group `G` and takes

- `h : IsSemidirectDecomposition P M U`, a decomposition `P = M ⋉ U` of
  subgroups of `G` (module `Langlands.Representation.Aubert.General.Parabolic`),
  with `hU : IsClosed (U : Set G)` and `hδ : IsUnimodularModulus U hU`
  (the modulus of `P` is trivial on `U`);
- a subgroup `H` with `U ≤ H` and `hPH`: every `g : G` is `p * x` with
  `p ∈ P` and `x ∈ H`;
- `τ : SmoothRep.{0, uG, max uG uV} ℂ G` with a nonzero vector, whose
  restriction `SmoothRep.restrictSubgroup H τ` is a projective object of the
  category of smooth representations of `H`, and whose untwisted relations
  `Jacquet.Localization.relations τ.representation U 1` are all of `τ` (the
  `U`-coinvariants of `τ` vanish);
- any `θ : SmoothRep.{0, uG, uV} ℂ M`.

The conclusion is that `τ` is not a subquotient
(`SmoothRep.IsSubquotient`) of the normalized induced representation
`(normalizedInductionFunctor h hU).obj θ`.

## Proof

Suppose `τ` is a subquotient: `q : C ↠ τ` with `i : C ↪ i^G_P θ`
(`SmoothRep.isSubquotient_iff_exists`). Restricted to `H`
(`SmoothRep.restrictSubgroupFunctor H`), `q` is still surjective, hence an
epimorphism (`SmoothRep.epi_iff_surjective`), and projectivity of `τ|_H` gives
an `H`-intertwiner `s : τ|_H ⟶ C|_H` with `s ≫ q = 𝟙`. The linear map
`ψ = i ∘ s : τ → i^G_P θ` is injective and commutes with the action of `H`.

Let `ℓ v = ψ(v)(1)` (evaluation at the identity, `Induction.eval`). For
`u ∈ U ≤ H`,
`ℓ(τ(u) v) = ψ(v)(u) = δ_P^{1/2}(u) θ(m(u)) ψ(v)(1) = ℓ(v)`
by `normalizedInductionFunctor_obj_apply`, the covariance
`normalizedInductionFunctor_covariant`, `closedHalfCharacter_unipotent` (the
half modulus is trivial on `U` because `U` is unimodular) and
`IsSemidirectDecomposition.projection_unipotent` (the projection to `M` kills
`U`). By `Jacquet.Localization.relations_le_ker_iff` the kernel of `ℓ` contains
the relations, which are all of `τ`; so `ℓ = 0`.

For `x ∈ H`, `ψ(v)(x) = ψ(τ(x) v)(1) = ℓ(τ(x) v) = 0`; for `p ∈ P`,
covariance gives `ψ(v)(p x) = δ_P^{1/2}(p) θ(m(p)) ψ(v)(x) = 0`. Since
`G = P H`, `ψ(v) = 0` for every `v`, and injectivity of `ψ` contradicts the
existence of a nonzero vector of `τ`.
