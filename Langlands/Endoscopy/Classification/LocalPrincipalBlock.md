# Block coordinates for twisted descent

`PrincipalCuts.blockGroup` equips the product Levi of the block shape with
its product topology, Borel measurable structure, a Haar measure and the
whole group as the distinguished open subgroup `LocalGroup.identity`.

`PrincipalCuts.exists_block` transports the standard parabolic $Q$, its
unipotent radical $U$ and the integral subgroup $K$ through the ambient
topological group identification $e$. The target twist is a continuous
involutive automorphism whose transport back to GL preserves the block
Levi and radical.

The homeomorphism $M\times U\simeq Q$ comes from
`TwistedVanDijk.parabolicProductHomeomorph` by transport on the radical
and the parabolic. Its composition with the closed subgroup inclusion is
the required closed embedding. The proof uses the block Levi normalizer
property and transports the integral factorization $G=QK$. Applying
[`exists_iwasawa`](LocalPrincipalMeasures.md) and then
[`exists_descent`](LocalPrincipalChart.md) gives the chart, preserving
the diagonal embedding and the specified radical in the new coordinates.
