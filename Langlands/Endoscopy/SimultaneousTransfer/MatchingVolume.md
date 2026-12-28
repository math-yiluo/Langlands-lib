# Comparing measures on matching source centralizers

For one entry of [LocalMatching](LocalCoordinates.md) take a regular
rational source point $p$ and an auxiliary regular point $\delta_1$ with
projection $\delta$. `LocalMatching.NeutralMap` records a continuous
homomorphism from the rational neutral centralizer of $p$ to that of
$\delta$, satisfying the [norm graph](NormCentralizerTransport.md) at
each element and [preserving local compact volumes](LocalVolume.md).
This construction uses the transfer conventions of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

`neutralMap` extracts these properties from the matching measure data when
$p$ belongs to the matching locus for $\delta_1$. The common diagram in
[LocalTransfer](MatchingRows.md) gives all pointwise graph witnesses, and
its restricted measure identity gives the volume condition. Only this
implication is used. In particular `NeutralMap` by itself need not supply
a single common diagram for all inputs.

## The commutative square

In characteristic zero `NeutralMap.unique` proves equality of the underlying
homomorphisms by uniqueness of the rational graph value. Consider two such
maps $f,g$ for aligned charts, with $L$ carrying $p$ to $q$ on the source
and $I$ carrying $\delta$ to the second projected point. Suppose $e$ is a
topological group isomorphism from the neutral centralizer of $q$ to that
of $p$ whose composite with the linear part of $L$ is the inclusion.
Transport the graph of $f$ by the alignment. At $e(x)$ the transported
source element is $x$, so uniqueness applied to the graph of $g$ gives
$j(f(e(x)))=g(x)$, where $j$ is the neutral isomorphism induced by $I$.
This is `NeutralMap.square`.

Given [target volume comparisons](TransitionAlignment.md), the comparison
on projected centralizers gives measure preservation by $j$ by Haar
uniqueness. Applying `LocalVolume.compare` to the square proves
`NeutralMap.volume`, the positive compact volume comparison for $e$.
