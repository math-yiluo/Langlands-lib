# Proof of the irreducibility criterion of Kaplan, Lapid and Zou, Lemma 5.4

This module proves `KPIrreducibilityCriterionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPIrreducibilityCriterionStatement`)
as the theorem `kpIrreducibilityCriterion`. This is Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Represent. Theory 27
(2023), Lemma 5.4, p. 1070 (PDF p. 30), for the composition \(\beta=(r)\):
let \(\tau\) be an irreducible genuine representation of the covered standard
Levi of a block shape \(B\), and \(\pi\) a nonzero genuine representation of
finite length of the cover. If \(\pi\) is a subrepresentation of
\(i_B(\tau)\) and a quotient of the opposite induction \(\bar i_B(\tau)\),
and \(\tau\) occurs with multiplicity one in the Jordan–Hölder series of
\(r_B(i_B(\tau))\), then \(\pi\) is irreducible.

The source proves the lemma as in the linear case (Mínguez and Sécherre,
Lemme 2.5) with Frobenius reciprocity, second adjointness and exactness of
\(r_B\). The Lean proof follows the same counting argument. In place of
second adjointness it uses the open-cell detection theorem
`kpUpperJacquet_hasOppositeInducingSubobject` (module
`Langlands.Covering.KazhdanPatterson.KPOppositeQuotientDetection`): the
irreducible inducing representation is a subquotient of the normalized upper
Jacquet module of the target of every nonzero map out of the opposite
induction. This is the only consequence of second adjointness that the
argument needs.

## The counting argument for an exact functor

`SmoothRep.one_le_of_isSubquotient_of_multiplicity`: if an irreducible
\(T\) is a subquotient of \(X\) and some composition series of \(X\) has
\(m\) factors equivalent to \(T\), then \(m\ge1\). The composition series
makes \(X\) of finite length; the count \(m\) equals the composition
multiplicity of \(X\) (`HasJordanHolderMultiplicity.unique` with
`compositionMultiplicity_witness`), which is positive exactly for the
irreducible subquotients (`compositionMultiplicity_pos_iff_isSubquotient`).

`SmoothRep.isIrreducible_of_exactImage_multiplicity_one`: let \(J\) be a
functor between categories of smooth complex representations that maps short
exact sequences of intertwiners to short exact sequences
(`Derivative.Mirabolic.MapsShortExactIntertwiners`). Let \(\pi\) be nonzero
of finite length with an injection \(j:\pi\to I\), and let the irreducible
\(T\) occur exactly once in a composition series of \(J(I)\). Suppose \(T\) is
a subquotient of \(J(V)\) for every nonzero subrepresentation \(V\) of
\(\pi\) (given by an injective intertwiner) and of \(J(W)\) for every nonzero
quotient \(W\) of \(\pi\) (given by a surjective intertwiner). Then \(\pi\) is
irreducible.

Proof. Suppose \(\pi\) is not irreducible. Being nonzero of finite length,
\(\pi\) has an irreducible subrepresentation \(i:V\to\pi\)
(`exists_irreducible_subrepresentation_of_finiteLength`). Its cokernel
\(W\) is nonzero, since otherwise \(i\) would be bijective and \(\pi\) equivalent to \(V\).
Both \(V\) and \(W\) are nonzero, so \(T\) is a subquotient of \(J(V)\) and
of \(J(W)\). Exactness of \(J\) on \(0\to\pi\to I\to\operatorname{coker}j\to0\)
and `jordanHolderShortExactDecomposition` split the single occurrence of
\(T\) in \(J(I)\) as \(a+b=1\) with \(a\) the count in a composition series
of \(J(\pi)\). Exactness on \(0\to V\to\pi\to W\to0\) splits \(a=c+d\) with
\(c\) and \(d\) counts for \(J(V)\) and \(J(W)\). Both are at least one by
the previous lemma, so \(1=a+b\ge2\), a contradiction.

## The cover

`kpIrreducibilityCriterion` fixes the topology of the cover given by the
local splitting and applies the counting argument with \(J\) the normalized
Jacquet functor `jacquetFunctor` of the semidirect decomposition of the
covered standard parabolic `kpParabolicTriple`. On genuine representations
it agrees with `kpNormalizedJacquet` by definition, so the multiplicity
hypothesis is used unchanged. The radical is a limit of compact subgroups
(`kpParabolic_radical_isLimitOfCompactSubgroups`), so \(J\) is exact
(`jacquetFunctor_mapsShortExactIntertwiners`) and the radical's modulus is
unimodular (`isUnimodularModulus_of_isLimitOfCompactSubgroups`). The same
holds for the opposite radical
(`kpOppositeParabolic_radical_isLimitOfCompactSubgroups`, using a lift of
the block reversal matrix). With trivial radical character the normalized
inductions `kpNormalizedInduction` and `kpOppositeNormalizedInduction` are
therefore isomorphic to the normalized parabolic inductions of the two
semidirect decompositions (`normalizedInductionIso`).

- Subrepresentations. For a nonzero \(V\) with injection into \(\pi\),
  compose with the given injection \(\pi\to i_B(\tau)\) and the isomorphism
  above. The resulting injection is nonzero, so its transpose under the
  first adjunction `firstAdjointnessAdjunction` is a nonzero map
  \(J(V)\to\tau\). (The induction functor is a right adjoint, so it
  preserves zero maps.) As \(\tau\) is irreducible this map is surjective,
  and \(\tau\) is a quotient, hence a subquotient, of \(J(V)\).
- Quotients. For a nonzero \(W\) with surjection from \(\pi\), compose the
  isomorphism above with the given surjection \(\bar i_B(\tau)\to\pi\) and
  with \(\pi\to W\). The composite is surjective onto the nonzero \(W\),
  hence nonzero, and `kpUpperJacquet_hasOppositeInducingSubobject` makes
  \(\tau\) a subquotient of \(J(W)\).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over a
  non-archimedean local field*, Represent. Theory 27 (2023), pp. 1041–1087,
  Lemma 5.4, p. 1070 (PDF p. 30).
  [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
- A. Mínguez and V. Sécherre, *Représentations lisses modulo ℓ de
  GL_m(D)*, Duke Math. J. 163 (2014), Lemme 2.5, cited by the source for the
  linear case.
