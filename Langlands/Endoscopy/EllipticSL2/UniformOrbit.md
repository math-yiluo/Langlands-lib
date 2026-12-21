# Uniform support near a regular elliptic parameter

In `Langlands.Endoscopy.EllipticSL2`, let $F$ be a proper normed field,
$d$ a nonsquare, $T$ the norm-one torus with its [matrix topology](CentralizerTopology.md)
and $G=\mathrm{SL}_2(F)$. For $u\in F^\times$ and either choice of index $i$,
`orbitFamily` is the continuous map in the two variables
$$
 (w,x)\longmapsto x^{-1}\delta_i(w)x,\qquad w\in T,\quad x\in G.
$$
For compactly supported $f:G\to\mathbb C$ and each regular $z=a+b\sqrt d$
($b\ne0$), `uniform_orbit_support` gives a compact $K\subset G$ such that
for all $w$ sufficiently near $z$ the pullback of $f$ by this map vanishes
off $K$ in the $x$ variable.

This strengthens [properness for one parameter](ProperOrbit.md). Choose a
compact neighborhood $B$ of $b$ disjoint from zero. For $w=a'+b'\sqrt d$
with $b'\in B$, the two column norms of $x$ can be recovered from $b'$ and
the off-diagonal entries of $x^{-1}\delta_i(w)x$, by the same calculation
with scaling $u$ or $1$. The recovery is continuous on $B$ times the
compact support of $f$. Pull the compact image back under the proper map
from $x$ to the two column norms to obtain $K$.

`groupOrbit_continuousAt` applies continuity of parametric integrals with
uniform compact support. It gives continuity of the [group integral](GroupIntegral.md)
at $z$ for continuous $f$ and a Borel measure finite on compact sets.
`groupOrbit_eventually_eq` treats locally constant $f$. Near every $(z,x)$
the values at $(w,y)$ and $(z,y)$ agree by local constancy. Compactness of
$K$ makes the neighborhood in $w$ uniform, and the integrands already vanish
elsewhere. These are regular-locus results for the orbital terms in
T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
pp. 58–59, (2.5.1) (`singapore-endoscopy-beyond-2024`, PDF pp. 71–72,
SHA-256 `4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
