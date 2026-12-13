# Limits of full Witt covectors over Cartier series

For a perfect field $k$ of characteristic $p$, `Converges s x` requires one full Witt covector over `Family p k` whose evaluation at each $n$ gives $s_n$ and whose limit gives $x$. This witness includes a nilpotent tail bound over the family ring. It makes the specialization of sums, Witt scalar multiples, Frobenius and Verschiebung immediate from the functoriality of `Full.map`.

Each series coefficient in each covector coordinate is eventually equal to the corresponding coefficient in $x$. In particular two converging sequences that agree after possibly different shifts have the same limit. These properties follow from `eventually_coeff` and extensionality, without imposing a topology.

`reverseWindow k m` uses the Witt vector coordinates $0,\ldots,m$ in reverse order as a covector, padding the rest by zero. It is additive by the truncated Witt vector presentation and commutes with coefficient maps. Assuming `WittSumsStatement p k`, `converges_partialSums` gives convergence of partial sums for terms supported in a common window whose individual coordinate sequences are represented by families with limit zero. The proof chooses the coordinate families, places them in reverse order in a Witt vector and applies `reverseWindow` to the Witt partial sums.

This construction adapts coefficient stabilization to the covectors used in the pairing of Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III, §5.2, pp. 155–157. In particular it allows sums in a common window even when the series exponents approach zero.
