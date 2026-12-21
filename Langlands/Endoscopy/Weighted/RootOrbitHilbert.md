# Hilbert 90 in root orbit coordinates

This is the vanishing of first cohomology used for the middle term of
the [norm sequence](RootNormSequence.md) associated to symmetric root
characters. The proof implements the degree-one Shapiro argument on
[embedding coordinates](RootOrbitUnits.md).

Fix a tower $F\subset L\subset\Omega$ with $\Omega$ normal over $F$
and Galois over $L$. For a locally constant cocycle $z$ and the
distinguished embedding $i_0$, restrict to $\operatorname{Gal}(\Omega/L)$
and evaluate at $i_0$. This gives a cocycle in the multiplicative group
over $L$. Restriction of scalars is continuous for the Krull topologies,
so the cocycle is trivial on the fixing subgroup of a finite extension.
The split torus coboundary theorem gives a unit $a$ with
$\tau(a)/z(\tau)_{i_0}=a$ for all elements of $\operatorname{Gal}(\Omega/L)$.

`transport` sends this unit to $\sigma(a)/z(\sigma)_i$ at
$i=\sigma i_0$. The cocycle identity gives its composition rule.
Two automorphisms taking $i_0$ to $i$ differ on the right by an
automorphism over $L$, which fixes $a$ for this transport. Consequently
these values define a tuple $b$ on the entire orbit. Applying the
composition rule once more gives $z(\sigma)=b^{-1}\sigma(b)$ in
`hilbert90`.
