# Coordinate points of the finite global band

Use the coordinates $\phi(v,\theta)$ of Kaletha, *Global rigid inner forms
and multiplicities of discrete automorphic representations*, Lemma 3.4.1.
For a root $x$ of order dividing the level exponent $n$, `LevelPoints.delta`
is the point whose value on $\phi$ is $x^a$ when $\phi(v,\theta)=a/n$
in $\mathbb Q/\mathbb Z$. The numerator calculation in `LocalPairing`
makes this independent of the integer representative and multiplicative
in characters. The definition works over any commutative ring in these
splitting coordinates.

The point is trivial outside the places of the level and multiplicative
in $x$. Under a transition from exponent $m$ to $n$, the coordinate index
projects to the smaller Galois quotient and the root becomes $x^{m/n}$.
Indeed, the same fraction has numerator multiplied by $m/n$ at exponent
$m$. On geometric points the Galois action translates $\theta$ on the
left and acts on the root.

The localization of the local point `levelDelta` is this global point at
$\theta=1$ over the local algebraic closure. In the product computing the
pairing, all factors except the identity factor are one. This agrees with
the character restriction in §3.4. `geometricLocalization_delta` transports
that equality back through the chosen embedding. It applies to any element
of the local inverse limit projecting to the indicated `levelDelta`.
