# Transferring bifinite coefficient bounds

`BifiniteInduction.memLp_intertwiner` transfers the bounds in
`HasTemperedBifiniteCoefficients` through an infinitesimal intertwiner $T$
between admissible Hilbert models. Only the receiving model needs a
$K$-invariant inner product. The result applies to coefficients with right
vector $Tx$ and test vector $y$, for Harish-Chandra vectors $x,y$.

This adapts the arguments of `CompactFiniteFunctionals` and
`HilbertQuotientCoefficientTransfer`. Pull back the functional given by $y$.
It vanishes on the inverse image of the orthogonal complement of the
$K$-span of $y$, a stable subspace of finite codimension. For such a subspace
$U$ in the source, project onto the orthogonal complement of its closure.
Admissibility identifies the kernel on Harish-Chandra vectors with $U$.
The image is dense and finite dimensional, hence the whole complement.
Factoring through this projection gives a continuous functional on the
source. `commonQuotientCoefficientEquality`, applied to $T$ and the identity,
identifies its coefficient with the desired one. Compact unitarity in the
receiving model implies bifiniteness, so the assumed bounds apply.

The coefficient convention is that of Knapp, *Representation Theory of
Semisimple Groups* (1986), §VIII.4, printed p. 215. The extension argument
is an internal step for Theorem 8.53(a) to (c), printed p. 260.
