# Generic Fourier equations on a projected lattice

The [generic trace calculation](GenericTruncatedTrace.md) uses a base chamber
and a fundamental domain. For a measured product, the original chamber
heights and an intrinsic lattice in the relative space are more natural.
`LeviBlock.LatticeSpectrum` expresses the Fourier hypothesis in these terms.

Let $B$ be a Levi block, $a$ its base flat, and $L$ the flat for $N$.
For a lattice $\Lambda$ in $a\cap L^\perp$ the hypothesis supplies a face
$Q$ with flat $L$, a finite additive group $S$ of order $n$, a map $i$ from
the classes to $S$, a character $\chi$, and a scalar $b$ satisfying
$b/\operatorname{covol}(\Lambda)=c$. For almost every $\xi$ in the relative
space, the [truncated masses](TruncatedClassCount.md)
$$
 u\longmapsto \chi(-i(u))\,bq^r\,B.\mathrm{truncatedFace}(Q,\Lambda,u,\xi)
$$
must satisfy `ClassSpectrum` with some coefficient $z$ satisfying $H(z)$.
The same $S,i,\chi,b$ work throughout. The coefficient may depend on $\xi$.

`GenericSpectrum.of_lattice` assumes the existence of a lattice basis and
integrality of the projected heights at every base chamber. A point defining
$Q$ gives an incident chamber. The lattice basis gives a fundamental domain
of nonzero real volume, equal to the covolume. Restrict the almost everywhere
statement to this domain. The [change of base chamber](LatticeTruncation.md)
then preserves each equation and its coefficient, yielding `GenericSpectrum`.

For an invariant cut, `faceLattice` is the image of the integral cocharacters
under successive projection to the fixed Levi flat and the relative space.
`IntegralRow.genericSpectrum` applies the preceding result using the
[lattice basis theorem](ProjectedHeightLattice.md) and the
[integral lifts of chamber heights](IntegralChamberHeights.md). The Fourier
equations remain a hypothesis.
