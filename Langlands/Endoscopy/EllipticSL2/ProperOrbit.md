# Properness of the elliptic orbit maps

In `Langlands.Endoscopy.EllipticSL2`, take a normed field $F$ which is a
proper metric space, a nonsquare $d\in F$ and a norm-one element
$z=a+b\eta$ of $F(\eta)$ with $\eta^2=d$ and $b\ne0$. For every
$u\in F^\times$, `orbitRep_proper` proves that both maps
$$
x\longmapsto x^{-1}\delta_i x,\qquad \mathrm{SL}_2(F)\to\mathrm{SL}_2(F),
$$
are proper for the [two representatives](Orbital.md). The calculation
works even when $u$ is a norm and the representatives are conjugate.
It gives a compactness argument for the elliptic orbital integrals in
T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
pp. 58–59, (2.5.1) (`singapore-endoscopy-beyond-2024`, PDF pp. 71–72,
SHA-256 `4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

The auxiliary `normForm` is $Q(s,t)=s^2-dt^2$. In the maximum norm write
each vector as $r w$ for $r\in F$ and $w$ on the unit sphere $S$, taking
$r$ to be a coordinate of largest norm for a nonzero vector. For compact
$C\subset F$, the values $c/Q(w)$ on $C\times S$ form a compact set by
anisotropy. Its preimage under squaring is compact by properness of a
nonconstant polynomial. Thus $Q^{-1}(C)$ lies in the image of a compact
set of pairs $(r,w)$ under scalar multiplication and is closed. This is
`normForm_proper`.

For $y=x^{-1}(\mathrm{scaled}\ z\ u)x$, direct multiplication gives
$$
 (u y_{12}/b,-u y_{21}/b)=
 (Q(u x_{22},x_{12}),Q(u x_{21},x_{11})).
$$
Here indices start at one. `columns_proper` recovers the closed inclusion
of $\mathrm{SL}_2(F)$ in matrix space from the two input pairs by a continuous
map. Applying properness of $Q$ in both coordinates proves properness of
the composite on the left, hence of $x\mapsto y$ by Hausdorffness.
Specializing `scaled_proper` to $u=1$ gives the unscaled case.
