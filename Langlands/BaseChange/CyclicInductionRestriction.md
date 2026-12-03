# Restriction of scalars and regular centralizers

Henniart–Herb, *Automorphic induction for GL(n) (over local nonarchimedean
fields)* (1995), §3.1, printed p. 139, uses restriction of scalars to embed
`GL_m(E)` in `GL_{md}(F)` and identifies its determinant with the norm of
the determinant over `E`. Sections 3.4 and 3.5, printed pp. 140–141, use
the same centralizer on both sides at a matrix regular semisimple over
`F`. The Lean declarations express these facts for the
[`restrictionEmbedding`](CyclicInductionTransfer.md) defined from an
arbitrary supplied basis. They use independent universes for the fields.

`restrictionColumnBasis` takes the tower basis of `E^m` over `F` and
reindexes it by `Fin (m * d)`. In these coordinates the matrix of the
restricted action is `restrictionMatrixAlgHom b m A`. The multiplication matrix map is injective, and block composition and reindexing preserve injectivity. The determinant comparison uses `det_restrictionMatrixAlgHom` and the determinant formula for the field norm.

The [étale centralizer algebra](RegularMatrixCentralizerAlgebraProof.md)
identifies the matrix commutant with a commutative polynomial quotient
when the characteristic polynomial is separable. Each scalar
multiplication by an element of `E` commutes with the restricted matrix.
Consequently any element of the commutant commutes with all of these
scalar multiplications and is `E`-linear. A commuting invertible
matrix and its inverse thus lift to inverse matrices over `E`.
`restrictionCentralizerMulEquiv` packages the resulting bijection. The
determinant identity implies that the restriction of the determinant
character to this centralizer is trivial when the character has the
norm subgroup as kernel.

With the specified module topology, an `F`-linear left inverse makes the
matrix restriction map a closed embedding. Passing to units preserves
this property. `restrictionCentralizerEquiv` uses the induced topology
to upgrade the centralizer bijection to a topological group isomorphism.
