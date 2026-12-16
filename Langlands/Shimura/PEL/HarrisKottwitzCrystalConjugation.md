# Transporting a crystalline frame under twisted conjugacy

Suppose $g^{-1}\delta\sigma(g)=\delta'$. The identity
$\delta^{-1}g=\sigma(g)(\delta')^{-1}$ makes right multiplication by $g$
intertwine `virtualPhi` for $\delta$ and $\delta'$, in that order.
This follows from the inverse in the definition of the operator.

`VirtualDatum.CrystalFrame.conjugate` precomposes the coordinates for
$\delta'$ with this right multiplication. Bijectivity preserves the spanning
condition. Associativity gives compatibility with the left algebra action.
Iterating the intertwining relation gives the descent identity for the
same period. By `KottwitzTriple.hodge_similitude`, the pairing scale is
multiplied by the image of the similitude multiplier of $g$ under the
original coefficient embedding.

`IsVirtualFrame.of_twistedConjugate` obtains a frame by
`IsVirtualFrame.comparison`, transports it in this way, and recovers the
integral denominator condition by `CrystalFrame.matches`.
