# Character of a single absolute adjoint line

For a topological group \(W\), a classical parameter \(\phi\) with split
twist and continuous component character \(\eta : W \to \mathbb C^\times\),
an arbitrary lattice vector \(\alpha\) and \(w\in W\),
`Parameter.rootValue` is the product

\[
   \prod_i \det(\phi.\mathrm{blockMatrix}(i,w))^{\alpha_i}.
\]

For `Parameter.determinant_root` assume \(\eta^2=1\), the split twist
fits the standard Levi \(L\), and \(L\) has the full lattice as split centre.
Fix a path \(P\) with `P.P₁ ⊆ positiveWeights L`. Choose a positive
absolute root \(\alpha\) of the dual group whose restriction belongs to
`P.P₁`. Then the displayed product equals the determinant at \(w\) of
the adjoint constituent for that restriction.

The proof uses an auxiliary path of positive systems, passing to the
opposite system and back by the identity on the ambient group. This
makes every initial positive weight a returning weight. Apply
`leviDeterminant` on its fibre. The split diagram acts by the identity
and `lines_eq_single` identifies the sum of the absolute roots with α.
Testing on the coordinate axes shows that each signed block cocharacter
is exactly its axis. Thus `Parameter.toClassical_blockDet` computes every
coordinate of the torus obtained by triangularization.

Keep these hypotheses and assume the parameter is bounded. Over the
complex Weil group take the trivial component character, and over the
real Weil group take `component`. Use a singleton presentation as in
`ArchimedeanBlockRanks`, with character \(\chi\) whose exponent has zero
real part. Then `RelativeGrading.complex_character` identifies
\(\chi(w)\) with the displayed product, and `real_character` does the same
for \(\chi(\mathrm{abelianCoordinate}(w))\) in the real case.
The determinant of the one-character sum model is the character
by the determinant formula for a direct sum with the zero space.
