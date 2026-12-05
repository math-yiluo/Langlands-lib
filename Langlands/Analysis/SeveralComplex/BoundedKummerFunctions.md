# Bounded holomorphic functions on a Kummer covering

`exists_bounded_covering_basis` constructs finitely many holomorphic, bounded functions on
a finite covering of a punctured polydisc. Over each open subset of the full polydisc, a
holomorphic function on the part of the covering above that subset has a unique expansion in
these basis functions with holomorphic coefficients, provided it is locally bounded over the
subset. Here local boundedness is required near every base point of the subset, including
points on the removed hyperplanes.

The local model comes from SGA 1, Exposé XII, proof of Théorème 5.1, step c) (printed p. 253,
[arXiv:math/0206203v2](https://arxiv.org/abs/math/0206203v2)). The basis is a consequence of
the Kummer description there and removable singularities along the boundary. The Lean proof
works with functions on a topological covering via `IsCoveringAnalyticAt`, which requires the
germ at each covering point to be pulled back from a holomorphic germ at its image.

## Proof

`nonempty_kummerLifts` supplies the finitely many lifts of a Kummer map \(K\) of
coordinatewise powers \(m_i\). Multiplying by the corresponding roots of unity permutes
the lifts. For each exponent vector \(b\) with \(0 \leq b_i < m_i\), `characterSpace`
consists of scalar vectors on the lifts that transform by the character of the monomial
\(w^b\). Multiplying such a vector by \(w^b\) gives a function that descends to the original
covering. Local inverses of \(K\) give its holomorphy, and the coordinate bounds give its
boundedness. The basis functions are obtained by choosing a complex vector-space basis of
each `characterSpace` and using the descended functions of those vectors.

For existence of the expansion, pull the given function back along each lift. Its local
bounds allow `exists_differentiableOn_extension_coord` to extend each pullback across the
removed hyperplanes. `exists_sum_monomial_mul_comp_kummerMap` decomposes each extension into
monomials \(w^b\) times holomorphic coefficients in \(K(w)\). Comparing related lifts and
using root-of-unity orthogonality shows that the vector of coefficients for each monomial
belongs to the corresponding `characterSpace` at every base point off the hyperplanes.
Extend the coordinate maps of the chosen vector-space bases linearly to all vectors on the
lifts and apply them to the holomorphic coefficient vectors. This gives holomorphic
coefficients on the whole open subset and the required expansion on the covering.

For uniqueness, a combination vanishing on the covering vanishes on all Kummer lifts.
Root-of-unity orthogonality at each base point off the hyperplanes forces each vector of
monomial coefficients to vanish, and independence of the vector-space bases gives zero
scalar coefficients there. Continuity extends these equalities across the hyperplanes.
