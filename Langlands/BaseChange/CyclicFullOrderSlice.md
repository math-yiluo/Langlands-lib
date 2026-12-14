# The full order slice at maximal twisting degree

Let $F$ and $E$ be $p$-adic fields with residue cardinalities $q$ and $q^d$, where
$d=m+1$. Suppose the kernel of the continuous circle character $\kappa$ of $F^\times$
consists of the elements of order divisible by $d$, using the additive order that gives
a uniformizer order one. Fix an integer slope $k\ge 0$. Use the Haar normalizations
of `cyclicSlopeOrbitalComparison`, giving the rings of integers and the standard maximal
compact subgroups mass one.

`cyclicFullOrderSlice` assumes compact germ expansions at slope $k$ for a point of
$\mathrm{GL}_d(F)$ with weight $\kappa\circ\det$ and a point of $\mathrm{GL}_1(E)$ with
trivial weight. At the second point suppose the rotation test of exponent $k$ and the
order slice of determinant order $k$ give the same nonzero orbital integral. Then at the
first point the orbital integrals satisfy

$$
 I_\kappa(\text{full order slice of determinant order }dk)
 =(-1)^{(d-1)k} q^{(d-1)dk/2}
 I_\kappa(\text{full rotation test of exponent }dk).
$$

Here `cyclicFullShape` scales the unique shape of rank one to the shape with one block
of size $d$. Both tests use the parahoric index normalization. This comparison imposes
no inequality between $d$ and $p$. It requires the two expansions and the rank-one
reference values explicitly.

The formula is a consequence of the compact germ and parahoric slice identities in
`CyclicCompactGermAtRank` and `CyclicSlopeOrbitalComparison`. The lemma
`cyclicFullRotationOrbital_pairing` applies `cyclicRotationSlopeTest` to remove the
slope cutoff and uses the signed rotation pairing from the expansion. The sign is
$(-1)^{(d-1)k}$, hence one on the rank-one side. Because every shape of rank one
is the singleton shape, these two values determine all shape pairings in the two
expansions. By `howeGermShapePairing_injective` the coefficient families are proportional,
with scalar the signed upper rotation integral divided by the lower one.
`cyclicSlopeOrbitalComparison` now gives the residue power. The equal nonzero reference
values cancel, without requiring the upper integral to be nonzero.
