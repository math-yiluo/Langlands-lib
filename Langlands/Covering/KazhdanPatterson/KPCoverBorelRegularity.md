# Regularity of diagonal Borel parameters

The unipotent roots of the standard Borel are the restrictions of the roots
indexed by ordered pairs `i < j`. The upper triangular chamber makes exactly
these roots positive, and the empty simple-root index implies that each
positive root restricts nontrivially to the split component.

The general root functional is computed on the determinant characters of the
singleton blocks. By restriction to the diagonal torus these become the
coordinate characters. The integral reflection data of the general linear
root datum and the Weyl invariance of the ambient form give
`B(x, α) = B(α, α) ⟨x, α̌⟩ / 2`. The coroot evaluation in the determinant basis
is the difference of the two coordinates. Complex linear extension gives
`kpBorel_rootFunctional`.

Taking real parts yields `kpBorel_isRegularParameter_iff`. A nonnegative lower
bound on the adjacent gaps also bounds the gaps for every `i < j`. The proof
adds the bound times the index to each coordinate and uses strict decrease
of the resulting sequence. By positivity of the root scales, the sum of
`max 0 R` divided by each scale gives a diagonal threshold sufficient for
general regularity at `R`. Conversely the sum of `max 0 R` multiplied by each
scale gives a general threshold sufficient for diagonal regularity at `R`.
Both implications are uniform in the parameter and hold also when no adjacent
pair exists.

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
§§2.1–2.2, pp. 190–191, uses the full character space and positive chamber
regularity for the Eisenstein series. Kazhdan–Patterson, *Metaplectic forms*,
§II.1, pp. 108–109, uses regularity for the Borel series with root twists of a
fixed inducing quasicharacter. The roots on pp. 39 and 57 give diagonal
exponents of sum zero for those twists. The regularity comparison applies to
all diagonal exponents, with the determinant direction disappearing from
every coordinate difference.
