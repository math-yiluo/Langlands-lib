# Homology of countable systems with finite terms

Let \(K\) be an inverse system of complexes of modules indexed by the natural numbers.
The map
\[
H_i(\varprojlim K)\longrightarrow\varprojlim H_i(K)
\]
is induced by the projections of the limit complex. It is an isomorphism if the
incoming term and the term in degree \(i\) of each complex in the system have
finite underlying sets.

An inverse system of nonempty finite fibres has a compatible section. The finite
sets satisfy the Mittag-Leffler condition, so their eventual ranges are nonempty
and their transition maps are surjective. A compatible family of homology classes
can therefore be represented by compatible cycles. For a compatible cycle whose
stage classes vanish, the same argument gives compatible preimages under the
incoming differential. The limit of complexes is computed term by term, so these
preimages establish injectivity. This is the finite-term case of the mechanism
behind EGA III.0, Proposition 13.2.3.

`isIso_limit_post_homology_of_finite_terms` proves invertibility of `limit.post`
for the homology functor. `limitHomologyIsoOfFiniteTerms` packages this map
as an isomorphism. The `limit.map_post` identity gives naturality in a map of
inverse systems. In a finite cochain model with finite torsion coefficients,
finiteness of the two terms follows from the model's finite bases.
