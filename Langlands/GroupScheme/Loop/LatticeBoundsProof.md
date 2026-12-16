# Clearing denominators for GL lattices

`Langlands.GroupScheme.Loop.latticeBounds` proves `LatticeBoundsStatement`.
Write $D=A[[t]]^r$ for the standard lattice and $L$ for the given one.
The proof uses that $A((t))$ is the localization of $A[[t]]$ at the powers
of $t$. It works over every commutative coefficient ring.

For each Laurent column, a common denominator for all its entries gives a
power of $t$ sending it into $D$. There is also a power sending the column
into $L$. Indeed the column belongs to the Laurent span of $L$ by fullness.
`IsLocalization.mem_span_iff` expresses it as an element of the disc span
of $L$ divided by a single power of $t$, and the disc span is just $L$.

`Lattice.uniform_power` replaces either pointwise power by a single power
on a finitely generated submodule. It takes the maximum of the exponents
on a finite generating set and uses span induction. The image $D$ of the
finite free module of power series columns is finitely generated, as is
$L$ by hypothesis. Applying this argument in both directions and taking
the larger exponent gives the symmetric bound. Multiplication by additional
powers preserves submodule membership, giving monotonicity as well.
