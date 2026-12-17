# Scalar equivariance of the paired twists

`Langlands.Ngo.Nonstandard.toralTwistEquivariance` proves [ToralTwistEquivarianceStatement](ToralDescent.md). This is the equivariance needed for the line bundle twist in Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), chapter 4, p. 56 and §4.18, p. 89. The theorem takes the two isomorphisms with their frame expressions and the two descended dilation structures as given. Only the second lattice index must be a unit.

Write $p$ for either split comparison map over $\operatorname{Spec}R$ and $f^*p$ for its pullback to $S$. The two algebra maps in `IsPairedTwistIso` satisfy the linear and invariant conditions of [toralDilationComparison](ToralDilationComparisonProof.md). Hence $p$ commutes with the given split scalar actions on all tests. The lemma `relativeAct_map` transports this identity to $f^*p$. Indeed, the definition of `ToralTwist.relativeAct` regards the unit on a test $T$ over $S$ as a unit on the same scheme over $R$. The adjunction between composition with $f$ and pullback along $f$ identifies points in these two descriptions. Naturality in the target carries composition with $f^*p$ to composition with $p$ and back.

For either descended map $q$, [Hitchin.Dilation.ofGm_equivariant_iff](../Hitchin/DilationOfGm.md) reduces the conclusion to
$$
 q(r\cdot x)=r\cdot q(x)
$$
for all test schemes $T$ over $S$, all $r\in\mathbf G_m(T)$ and all source points $x$ over $T$. By `EtaleRightTorsor.hom_ext` it suffices to precompose with maps $U\to T$ on which a frame is given. Naturality restricts $r$ and $x$ to $U$. The frame chart is bijective on points, so the restricted $x$ has a split coordinate. The frame expressions for $q$ and both [dilations](../ToralTwistDilation.md) now identify the desired equality with the chart image of the identity for $f^*p$. The Cartan case uses `space_chart` and the first split identity. The characteristic case uses `base_chart` and the second.
