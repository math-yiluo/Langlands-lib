# Comparing logarithmic constants on the two fixed centers

`InvariantCut.Diagram.pairedArcs` constructs a sequence on each side
of the torus map in `DiagramCut`. The two sequences correspond term
by term and recover logarithmic constants on their respective tori.
This gives a derived comparison for the central shifts in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.1, pp. 300–301 and II.4.4–8, pp. 303–309. The numerical input is
`ExponentialBound` from I.6.1 (Hyp), p. 157, together with the bound on
the number of absolute source roots by the dimension parameter.

## The factors in the pullback

Take invariant cuts in the source and target root data, real
cocharacter coordinates, bases for the two image lattices and root set
hypotheses on the two relative systems. Assume the twist occurs in the
source action, and that a target character restricts to zero precisely
when its pullback does. Use an ambient diagram with the specified
minimal periods in its root table.

Write $R$ for `matrix` and $p$ for the residue characteristic.
The integral lifts in `matrix_lifts` show that the real character
pullback is injective. Indeed, pairing a pullback with the lift of
index $j$ reads off the $j$-th coordinate times a nonzero integer.
By `matrix_norms`, the pullback of a nonzero restricted target root is
an orbit sum or twice that sum. All terms in the sum restrict to the
same source label $\beta$, which is nonzero by injectivity. This gives
`norm_mem`.

Let $N$ be the number of absolute source roots. For $N+1<p$, every
minimal orbit length $r$ is positive and at most $N$, so $p$ does not
divide $r$. In the doubled case a source root exists and hence $p>2$.
Thus `factors` writes each pullback as $m\beta$, with $m=r$ or $2r$
prime to $p$. For $p>5$, `twistRoots` and `pull_expansion` also give
the full pullback of an expansion by `twistPullback`.

## A common parameter

Work over a nonarchimedean local field of characteristic zero. The
number of relative source roots is at most $N$. The dimension hypotheses
give $N+1<p$, so `LeviRootCoordinates.exists_direction` supplies a
source line with integral direction $w$ and nonzero multiplier $d$.
Every nonzero source root label pairs with $w$ to give $d$ times an
integer prime to $p$. By `factors` the direction $Rw$ has the same
property on the target with the very same $d$. This is `LogLine.push`.
The common multiplier lets `map_scaledArc` identify the image of the
source sequence with the target sequence.

`PairedArcs.constant_eq` applies the two expansions separately, with
`coordinateRadius` on each torus. Generic equality after composition
holds eventually on the source sequence by convergence and regularity.
Uniqueness of polynomial approximation along that sequence gives equal
polynomials, hence equal constants. `InvariantCut.Diagram.constant_eq`
specializes this argument to the two cuts. This comparison needs neither
an additional $p>5$ hypothesis nor bounds on the individual simple-root
coordinates. It assumes both expansions and their generic comparison.
