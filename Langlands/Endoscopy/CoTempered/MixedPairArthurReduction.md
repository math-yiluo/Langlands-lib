# Arthur's action on a product of two Arthur rows, from the realization by strings

`mixedPairArthur_of_strings` proves the implication
`MixedPairStringsStatement → MixedPairArthurStatement`.
[`MixedPairStringsStatement`](MixedPairStrings.md) realizes two representations with
given A-parameters as unitary row quotients of centered discrete-series strings.
[`MixedPairArthurStatement`](MixedPairInputs.md) is AGIKMS Theorem 1.9.1 for a product
of two Arthur rows. This module proves only the implication. It does not prove
`MixedPairStringsStatement`.

## Proof

Let $P$, $Q$, $R$ be Arthur rows with $\iota: R\cong P\times Q$ at the exponents
$(0,0)$. The parameters of $P$ and $Q$ satisfy the hypotheses of
`MixedPairStringsStatement`. It gives strings $A$ on the shape
$B$ = `BlockShape.ofPair a b` with discrete series $\tau$, such that the pair blocks
$(P, Q)$ (`pairBlocks`) are unitary row quotients. Then `twistedValue_eq_arthur`
([`MixedPairCore`](MixedPairCore.md)) applies with the following data:

- the block sizes $a, b > 0$;
- $w$ the transposition of the two blocks, for which $\operatorname{rev}(w^{-1}i) = i$
  is checked on both indices;
- the block actions, their twisting identities and their normalizations, assembled by
  `Fin.cases` from `P.action`, `Q.action`, `P.twists`, `Q.twists`, `P.normalized` and
  `Q.normalized`;
- the block equivalences `pairEquivalences`, whose underlying maps are the block
  actions by definition of `twistEquiv`;
- the row $R$ with `R.normalized` and `R.irreducible`;
- the exponent `![0, 0]`, which equals $0$;
- the isomorphism $\iota$, since `pairModel P Q 0 0` is the induction of the pair blocks
  at `![0, 0]`.

In `MixedPairArthurStatement` the reference blocks are the blocks themselves.
`IsPairTwistedValue` unfolds to `IsReferenceTwistedValue` with $\rho = \pi$. That is
`TwistedGL.IsTwistedValue` by definition: `IsReferenceNormalizedPresentation` with
$\rho = \pi$ has the body of `IsNormalizedPresentation`, as
[`MixedPairTwisted`](MixedPairTwisted.md) explains. So the conclusion of
`twistedValue_eq_arthur` is the conclusion of the statement.
