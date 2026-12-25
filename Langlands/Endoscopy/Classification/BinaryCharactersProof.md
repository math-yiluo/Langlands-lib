# A character quotient from torus weights

`binaryCharacters` uses `EvenOrthogonal.binary` to supply the coordinate with its diagonal and inversion identities. The field of the given local datum has characteristic zero via its algebra structure over the $p$-adic numbers.

## Passing from a line to a functional

Let $U$ be the abelian identity subgroup of index two. Given a nonzero $U$-eigenvector $v$ with character $\chi$, take one translate of $v$ for each coset in $G/U$. Every translate by $G$ is a scalar multiple of one of these. The orbit spans the model by irreducibility, so the model is finite dimensional. `LocalGroup.ContainsLine.toQuotient` applies `DualEigenfunctional.exists_dual_eigenvector` to the commuting restricted operators and the common eigenvector. The resulting nonzero functional satisfies $f(\rho(t)x)=\chi(t)f(x)$ for all $t\in U$. A modulus-one bound on the character now gives `CharacterQuotient`.

## Compact and split cases

For compact $U$, smoothness gives each vector a finite $U$-orbit. In the span of the orbit of a nonzero vector, the commuting operators have a common eigenvector. Their eigenvalues give a character because this is a group action. Since scalar multiplication on the nonzero eigenvector is injective in the scalar, its finite orbit implies finite character image. Each character value thus has finite order and modulus one.

In the split packet take the specified Weil representative and restrict it to the Weil group. The compact closure in the definition of an A-parameter gives an invariant inner product on its standard space by `WeilSpectrumProof.exists_core_of_isCompact`. Every indicated eigenvalue has modulus one for this inner product. Surjectivity of the reciprocity map and of the two coordinate maps gives the same bound everywhere on $U$. Apply the eigenline argument separately at each occurrence. The other implication in `TemperedTests` is vacuous by the given abelian index-two hypothesis.
