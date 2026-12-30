# Height cutoffs and finite coset covers

The lemmas in `CartanTruncation` provide the measure and covering
arguments for `CartanCountingStatement`.

## A common mass

Write $M(x)$ for the Haar measure in the closed subgroup $T$ of the
height ball of radius $x$. These balls are compact by closedness, and
for $x\ge0$ they are open neighborhoods of the identity. In particular
$0<M(0)<\infty$. Given $L\ge0$ and $\eta>0$, the lemma `ratio` finds
$x\ge0$ with $M(x+L)\le(1+\eta)M(x)$. Failure of this inequality would
force $M(nL)\ge M(0)(1+\eta)^n$ for all $n$. The assumed polynomial
bound divided by $(1+\eta)^n$ tends to zero, giving a contradiction.

In `cutoff`, choose $k\ge0$ bounding the height on the prescribed compact
set $C$. Use $L=5k$ and $\eta=\min(1,\epsilon)$. Set $m=M(x)$ and take
$D$ to be the height ball of radius $x+2k$ in the group. For $p,q\in C$,
subadditivity and symmetry put $\{t:p t q\in D\}$ between the subgroup
balls of radii $x$ and $x+4k$. Multiplication of the latter ball on the
right by any element of $T\cap C$ still lands inside the ball of radius
$x+5k$. This last ball has mass at most $(1+\eta)m\le2m$.

## Covering and packing

`pack` covers a compact set in a group by left cosets of a compact open
subgroup $J$. A finite subcover exists by openness. Form the finite set
of distinct cosets in that cover and pick representatives. Distinct cosets
are disjoint and each has measure equal to the measure of $J$ by left
invariance. If the right product of the compact set with $J$ lies in a
second compact set, the measure of this second set bounds the number
of cosets times the measure of $J$.

`enlarge` covers $C s D$ for a finite set $s$ and compact sets $C,D$ by
at most a constant times $|s|$ double cosets of an open subgroup $K$.
It uses finite coset covers of $C^{-1}$ and $D$ so the factors in $K$
occur on the outside. Finally `extract` uses separation of the parameters
by $K$ double cosets to recover at most one parameter in each of a given
finite family of double cosets.
