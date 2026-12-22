# Passing from the integral pinning to the diagram origin

`DiagramPinnedOriginStatement` is a compatibility statement for the two
coordinates on the twisted Levi in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§1.10–1.11, pp. 117–118, and §2.1, p. 122.
Compare also *L’endoscopie tordue n’est pas si tordue*, May 2006 manuscript,
§4.4, p. 49, for the geometric chart and the integral coset.

Here `G` is the ambient group, `D.G` is the Levi $M$, `m` is its inclusion
and `D.H` is the endoscopic group $M'$. Over a characteristic zero
nonarchimedean local field, take a `TwistedLeviModel` with its ambient
Waldspurger bound. Assume the correction satisfies `IsCorootCorrection`,
the Levi models coincide, the pinned automorphism restricts to `D.θ`, and
the reference torus after extension to $F^{\mathrm{nr}}$ identifies with
the pinning torus compatibly with the embeddings in the Levi.
`DiagramReference.MapsCenter` is the additional hypothesis that every
geometric reference torus point central in the ambient group maps by
$\xi$ into the center of $M'$.

Let $o$ be a point of a geometric twisted $M$-space `C` acting by the
restriction `T.δM` of the automorphism of the rational origin `U.origin`.
The proposition asks for an unramified integral reference torus point
$t$ mapping to the prescribed pinning correction, a `DiagramCentralCocycle`
and a `DiagramOrigin`. Writing $i$ for the reference embedding into $M$,
the prescribed values are
$$
z(\sigma)=t\,\sigma(t)^{-1},\qquad
\delta=i(t)o,\qquad x=i(t)^{-1}.
$$
Thus $\delta$ acts by the pinned automorphism and $x\delta=o$ acts by
`T.δM`. The cocycle must be locally constant and trivial on inertia,
central in the Levi and central after transport to $M'$. Its values and
the pinned automorphism of $M$ must have finite order prime to the
residue characteristic. The correction itself need only be integral
with the given coroot condition. The exponent in `ChartOrderBound`
applies equally to a discrepancy and its inverse.

The sign follows §1.10, p. 117. The formula printed in §2.1, p. 122,
is its inverse. To check the convention, give the geometric space the
rational structure with origin $o$. Then
$\sigma(\delta)=i(z(\sigma))^{-1}\delta$, so a point $a\delta$ is
rational precisely when $\sigma(a)=i(z(\sigma))a$ for every $\sigma$.
This is `DiagramCentralCocycle.Rational` and agrees after transport by
$\xi$ with the rationality equation for $\psi_{z'}$ in §1.11.

Lean expresses this calculation without a separate Galois action on `C`.
For every point, rationality of its coordinate at $\delta$ is equivalent
to membership in $M(F)o$. For $a\in M(F)$ the ambient translate
$m(a)\,\mathrm{U.origin}$ lies in the twisted hyperspecial coset exactly
when the coordinate of $a o$ at $\delta$ belongs to the unramified unit
subgroup of the Levi model. This file states these comparisons.
