# A cuspidal summand is determined by its finite constituents

`GeneralLinearDiscreteCuspidalUniquenessStatement F r` concerns two closed
irreducible subrepresentations of canonical `L²([GL_{r+1}])` over a number
field. Suppose the first is contained in the full almost-everywhere cuspidal
subspace and that at every finite place outside a finite set a finite
constituent of the first is equivalent to one of the second. Then the two
subrepresentations are equal. The field and the local carriers are in
universe zero. The compactness of the additive adele quotient is supplied in
the proof by `compactSpace_adeleQuotient`.

## Proof

`realize_cuspidal_summand` uses
`generalLinearCanonicalCuspidalSummandRealization` to identify a cuspidal
summand as the closure of the canonical form classes of a cuspidal
realization `S`. The canonical projection identifies `S` with the numerator
modulo zero. Transporting the faithful class map through this equivalence
makes the resulting operator subquotient a canonical summand realization.
`cuspidal_has_singleton_support` takes a spectral presentation of `S`
assembled from its irreducible admissible finite slice. By
`singleCuspidalBlock_isobaric` and `cuspidalIsobaricSupport`, the resulting
subquotient has the singleton consisting of the full cuspidal class of `S`
as a cuspidal support.

If a summand is outside the cuspidal subspace, its intersection with that
closed invariant subspace is zero by irreducibility. The canonical `L²`
class of a cusp form in its realization belongs to this intersection, so the
injective class map forces its image in the subquotient to vanish.
`cuspidalSupportExistence_of_cuspidal_projection_eq_zero` therefore gives a
finite support with at least two blocks. `cuspidalSupportUniqueness` matches
that finite datum with the finite part of any all-place support, so the
multiset of the latter also has at least two elements.

`generalLinearDiscreteCuspidalUniqueness` compares the singleton support
of the first summand with an all-place support of the second using
`cuspidalSupport_eq_of_matching_finiteConstituents`. Equality of the
multisets forces the second to lie in the cuspidal subspace. Comparing the
two singleton supports gives equality of the cuspidal isomorphism classes.
`cuspidalOperatorMultiplicityOne` gives equality of the two spaces of
forms, hence of the closures of their canonical `L²` classes.

## Sources

This is the cuspidal case of the support argument in Badulescu,
Proposition 4.1. The several-block result uses the constant-term
construction of cuspidal support and its uniqueness, and the final equality
of subspaces uses multiplicity one for cusp forms.

- A. I. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity
  one and classification of automorphic representations*, Invent. Math.
  172 (2008), proof of Proposition 4.1, p. 411. Registered as
  `badulescu-2008-global-jl`.
- H. Jacquet and J. Shalika, *On Euler products and the classification of
  automorphic forms II*, Amer. J. Math. 103 (1981), Theorem (4.4),
  p. 809 (PDF p. 34), for the comparison of support data. Registered as
  `jacquet-shalika-1981-euler-products-ii`.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*
  (2024), Theorem 9.7.3, pp. 265–266, and Theorems 10.7.1 and 10.7.5
  with Corollary 10.7.3, pp. 286–288, for the realization and support
  comparisons. Registered as `getz-hahn-2024-automorphic-representations`.
- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004), §1.2,
  pp. 201–202 (PDF pp. 204–205), for multiplicity one due to
  Piatetski-Shapiro and Shalika. Registered as
  `cogdell-2004-analytic-theory-gln`.
