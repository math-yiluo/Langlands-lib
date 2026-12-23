# Comparison of general and trace-indexed orbital integrals for SL₂: the proof

This module proves [`NormalizationStatement`](Normalization.md) as the theorem `SL2.normalization`. It holds for $\mathrm{SL}_2$ over every number field $F$, for every trace index, every equivalence $e$ from nonsplit traces to strongly regular elliptic classes, all general orbital data $m$ for the identity twisting, and all transported torus measures. No hypothesis is added.

The proof is the single application

$$\texttt{normalization} = \texttt{normalization\_of}\ \texttt{strongIndex}\ \texttt{regularOrbitFiniteness}.$$

The two inputs are proved in the Library:

- `strongIndex : StrongIndexStatement` ([StrongIndexProof](StrongIndexProof.md)) describes the strongly regular elliptic classes of $\mathrm{SL}_2$ in trace coordinates. It identifies the centralizer torus of each strong representative, which gives $\tau_1 = 2$.
- `regularOrbitFiniteness : RegularOrbitFinitenessStatement` ([RegularOrbitFinitenessProof](../RegularOrbitFinitenessProof.md)) shows that only finitely many stable and adelic classes meet a compact set. This makes the orbital sums finite.

The implication `normalization_of` is proved in [NormalizationSums](NormalizationSums.md). It regroups the sums over strong classes as sums over traces and compares their supports. It uses the pointwise comparison of the two normalizations from [NormalizationPointwise](NormalizationPointwise.md). That module moves the centralizer measures along a rational $\mathrm{GL}_2$ conjugation onto the standard norm-one torus and compares the two orbital quotient measures there.

## Sources

The statement follows the normalization of the regular elliptic orbital integrals in Labesse and Langlands, *L-indistinguishability for SL(2)*, §5, (5.7), and in Kottwitz, *Stable trace formula: elliptic singular terms*, §9; see [Normalization](Normalization.md) for the exact citations. The Lean proof does not follow a written argument. It assembles the Library results named above.
