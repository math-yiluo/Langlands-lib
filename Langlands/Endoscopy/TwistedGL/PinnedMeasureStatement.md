# Pinned transport of the inversion measure

`PinnedMeasureStatement` states the change of variables needed for the left
rectangle in AGIKMS, Theorem 3.4.2, pp. 71–72. Lemma 3.2.1, p. 66, gives the
transport of the signed Weyl representative. Here the measure is specified
as well, using the normalization of §1.2 and the integration convention of
`NormalizedIntertwining.IsIntertwiningIntegral`.

For a block shape \(B\) and a permutation \(\sigma\), write \(U\) for the
standard radical and \(U'\) for the target radical conjugated back by the
inverse lift. The pinned twist \(\theta\) reverses the shape and changes
\(\sigma\) to \(r\sigma r\), with \(r\) reversal on the block indices. It
carries \(U'\) onto the corresponding conjugated radical, and the two
integration quotients are homeomorphic by \([x]\mapsto[\theta(x)]\).
The pushforward of the inversion measure is exactly the inversion measure
for the new data for every common additive Haar measure on the field. In
particular this applies to the self-dual measure used for normalization.

This is a derived measure assertion. In the chart on the inversion subgroup,
transposition and reversal relabel the roots, the diagonal signs act by
multiplication by units \(\pm1\), and the field automorphism preserves
additive Haar measure since it is a continuous involution. Inversion of a
unipotent matrix contributes the negative of each root coordinate plus a
polynomial in coordinates of strictly smaller gap. These triangular changes
preserve the product of the coordinate measures. The statement concerns
the induced map on the entire quotient, including its formula on arbitrary
representatives.
