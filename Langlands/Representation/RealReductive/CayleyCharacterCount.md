# Character sums and the commutant dimension

`ParabolicPair.HasFineRegularCharacterSum` combines a regular character identity on the norm-one subgroup with fine basic data and purely imaginary exponents for every term on the right. The identity uses regular representatives for Haar integration on that subgroup and compares them at every ambient regular element there. It imposes no irreducibility condition on the resulting inductions.

`ParabolicPair.hasFineInductionSum_of_regularCharacter_count` applies to a group of inner type equal to its norm-one subgroup and with zero split Lie center. Suppose an imaginary normalized induction \(\pi\) of an irreducible unitary coefficient has the same regular character as a sum of \(n\) imaginary inductions of fine basic data. If

\[
\dim_{\mathbb C}\operatorname{End}_G(\pi)\le n
\]

for the bounded commutant, then each of those inductions is irreducible, they give an orthogonal Hilbert decomposition of \(\pi\), and equality holds in the dimension bound. The input character identity is `HasRegularCharacterSum`, with the trivial split character. The dimension bound is a separate hypothesis.

This implements the counting argument in Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups* (1983), §3.7, in a form derived from finite orthogonal decomposition and character uniqueness. It does not require a particular construction of the character identity or of the upper bound.

## Proof

1. Pass to ordinary distribution characters by `IsRegularCharacterFunction.character_fullSlice`. Regular points have full measure on the norm-one subgroup by `innerTypeRegularHaar`. Integration therefore carries the identity to every global test. The ordinary character of each induction exists by the multiplicity bound for its coefficient, its transfer by `hasKTypeMultiplicityBound_normalizedInduction`, and `globalCharacter`.
2. Use `exists_isOrthogonalSumOf_normalizedInduction` for the source and for each proposed term \(\tau_a\). This step requires irreducible unitary coefficients and imaginary exponents. The terms themselves can be reducible. Add the characters of their irreducible summands \(\delta_{a,b}\) by `IsOrthogonalSumOf.hasGlobalCharacterSum`. Character uniqueness in `IsOrthogonalSumOf.of_hasGlobalCharacterSum` gives an orthogonal sum of the \(\delta_{a,b}\) for \(\pi\).
3. The projection \((a,b)\mapsto a\) is surjective since each induction is nonzero. By `IsOrthogonalSumOf.card_le_finrank_commutant` the number of pairs is at most the dimension of the commutant, hence at most the number of indices \(a\). The projection is bijective. In each block the unique summand inclusion is now surjective, giving an equivariant Hilbert isometry. Reindexing and changing the summand models finishes the proof. The same cardinality inequality gives the reverse dimension bound.

The ordinary character form `normalizedInduction_isOrthogonalSumOf_of_globalCharacter_count` works without the restrictions on the split center and norm-one subgroup. `HasGlobalCharacterSum.isOrthogonalSumOf_of_commutant_bound` isolates the argument for arbitrary finite orthogonal decompositions of unitary representations on groups of inner type.
