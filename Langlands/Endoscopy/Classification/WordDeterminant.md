# Opposite-component cancellation for all normalizer words

This criterion concerns the operator side of (A-LIR) in [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.10, pp. 29–31, with the full even orthogonal convention of Remark 1.6.2. It derives a support property before comparing the operator distribution with the target packet. In particular, no decomposition into irreducibles or multiplicity condition at the target enters the argument.

## Pairs over the residual packet

Let $p$ be a presentation, $\chi$ a character of the target group with values in $\mathbb C^\times$, and suppose the central relation has determinant zero. `ReflectionPairs` asks for a determinant twist of the residual spectrum and a compatible action on residual occurrences. For each occurrence $j$, let $c_j$ be its supporting class and $a(j)$ its partner. Require a single equivalence
\[
 E_j:\chi\otimes I(c_j)\longrightarrow I(c_{a(j)})
\]
for which every good block reflection has the covariance sign of its image in the component quotient. The signs are expressed using `DetCovariant` from [InducedDeterminantStatement](../Tempered/InducedDeterminantStatement.md). Distinct occurrences can use different equivalences even when their labels agree.

## Proof

`Descent.covariant` assumes [descent of the paired operators](ComponentInduction.md). On the residual subgroup the operators act by the residual packet characters. Their ratio is the determinant sign by the action on occurrences, and padding preserves determinant because each retained block has the same dimension. Permutations and bad block reflections belong to the kernel, where the two operators are identities. The remaining reflections use the assumed covariance. The paired operators multiply, as do the signs. The [normalizer generators](NormalizerGroup.md) therefore suffice since the normalizer is finite and its subgroup and submonoid closures coincide.

`ReflectionPairs.vanish` assumes also that $\chi$ equals $1$ on the designated identity subgroup and $-1$ elsewhere. Write $s$ for the determinant of the component of a word. On a test supported on component $s+1$, the sign from the operator and the sign from twisting the test multiply to $-1$. The [single-term trace identity](../Tempered/GeneratorTrace.md) thus negates each contribution under $a$. Reindexing the finite sum by this permutation proves that the sum, and hence the normalized value, is zero. The existence of the residual action and the good reflection equivalences remains an input.
