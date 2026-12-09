# `F^(0,∞')` is an equivalence onto slopes `< 1`

The module `Langlands.Correspondence.Laumon.LocalFourierEquivalenceProof` proves
`LocalFourierEquivalenceStatement` (module `Langlands.Correspondence.Laumon.LocalFourierInverse`)
as `localFourierEquivalence`, at the universe `u` of the finite field. The statement is Laumon
(1987), (2.4.3)(i) b)–c) and (ii) b), printed p. 163, with (2.5.4)–(2.5.6), printed pp. 167–169:
for a nontrivial `ψ` and every compatible system `S`, there is an equivalence `e` from the
arithmetic lisse sheaves at the origin onto those at the dual infinity with all slopes `< 1`
whose functor lifts `F^(0,∞')`; its inverse is naturally isomorphic to `W ↦ a^* G(W)(1)` for a
lisse lift `G` of `F^(∞',0)` on these inputs; and `e` preserves and reflects irreducibility of
the arithmetic monodromy.

## Proof

The theorem is the implication `localFourierEquivalenceReduction`
(`Langlands.Correspondence.Laumon.LocalFourierEquivalenceReduction`, proving
`LocalFourierEquivalenceReductionStatement`) applied to proofs of its four premises:

1. `localFourierLeftComposition` (`Langlands.Correspondence.Laumon.LocalFourierLeftCompositionProof`):
   `LocalFourierLeftCompositionStatement`;
2. `localFourierExchangedComposition`
   (`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionProof`):
   `LocalFourierExchangedCompositionStatement`;
3. `localFourierSlopeLessThanOne` (`Langlands.Correspondence.Laumon.LocalFourierSlopeLessThanOneProof`):
   `LocalFourierSlopeLessThanOneStatement`;
4. `localFourierReflectionTateInvariance`
   (`Langlands.Correspondence.Laumon.LocalFourierReflectionTateInvarianceProof`):
   `LocalFourierReflectionTateInvarianceStatement`.

`#print axioms localFourierEquivalence` reports `propext`, `Classical.choice` and `Quot.sound`.
