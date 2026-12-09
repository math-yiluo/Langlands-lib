# Slope bound for `F^(0,∞')`

The module `Langlands.Correspondence.Laumon.LocalFourierSlopeLessThanOneProof` proves
`LocalFourierSlopeLessThanOneStatement` (module `Langlands.Correspondence.Laumon.LocalFourierInverse`)
as `localFourierSlopeLessThanOne`, at the universe `u` of the finite field. The statement is
Laumon (1987), (2.4.3)(i) b), printed p. 163, with (2.5.4)–(2.5.6), printed pp. 167–169: for a
nontrivial `ψ`, every compatible system `S` and every arithmetic lisse input `V` at the origin,
the local Fourier stalk `F^(0,∞')(V)` is the arithmetic monodromy of a lisse sheaf at the dual
infinity all of whose slopes are `< 1`.

## Proof

The theorem is the implication `localFourierSlopeLessThanOneReduction`
(`Langlands.Correspondence.Laumon.LocalFourierSlopeBoundReduction`, proving
`LocalFourierSlopeLessThanOneReductionStatement`) applied to proofs of its four premises:

1. `localFourierLeftComposition` (`Langlands.Correspondence.Laumon.LocalFourierLeftCompositionProof`):
   `LocalFourierLeftCompositionStatement`;
2. `localFourierExchangedComposition`
   (`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionProof`):
   `LocalFourierExchangedCompositionStatement`;
3. `localFourierZeroInfinityRankSwan`
   (`Langlands.Correspondence.Laumon.LocalFourierZeroInfinityRankSwanProof`):
   `LocalFourierZeroInfinityRankSwanStatement`;
4. `localFourierReflectionTateInvariance`
   (`Langlands.Correspondence.Laumon.LocalFourierReflectionTateInvarianceProof`):
   `LocalFourierReflectionTateInvarianceStatement`, the functor `W ↦ a^* W(1)` is fully faithful
   and keeps the local invariants.

`#print axioms localFourierSlopeLessThanOne` reports `propext`, `Classical.choice` and
`Quot.sound`.
