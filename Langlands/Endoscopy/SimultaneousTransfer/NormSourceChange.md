# Changing the source coordinates of a matched pair

Consider norm diagrams $D,B$ for two rational matches. `D.sourceChange B`
is the geometric group element $z=x_B^{-1}x_D$, where $x_D,x_B$ are
the source conjugators. It takes a translation $a$ in the first source
to $zaz^{-1}$ in the second. This construction compares translations in
the rational matching relation of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, I.2.4 (pp. 34–35), in the local transfer
setting of I.4.11(i) (pp. 95–96).

Suppose the target conjugators agree. `MatchCoordinates.shift` works in
characteristic zero. If $a$ centralizes the first source in the twisted
sense, has corresponding target translation $v$, and $zaz^{-1}$ is
rational, then translating the second target by $v$ gives another rational
match. Indeed `MatchCoordinates.centralizer` supplies a common torus
coordinate, and multiplying the second torus parameter by this coordinate
translates both norm equations.

`NeutralMap.rational_sourceChange` establishes the rationality hypothesis
for every rational point of the first neutral centralizer. It uses
`LocalMatching` over a nonarchimedean local field of characteristic zero,
auxiliary points in the same regular slice, and continuous neutral maps
$f,g$ with $g$ open. `open_neutralMap` obtains such maps from compatible
measures. The proof proceeds as follows.

1. The two target neutral subgroups agree by `RegularSlice.Same.neutral`.
   Openness of $g$ and continuity of $f$ imply that, given any neighborhood
   of one in the second source subgroup, every sufficiently small $a$ in
   the first admits $b$ in that neighborhood with $f(a)=g(b)$ on points.
2. By `MatchCoordinates.difference` the quotient of the two conjugated
   source coordinates belongs to `fixedKernel`. This set is finite by
   finite geometric outer order. Equip the algebraic closure with the
   spectral norm. Scalar extension is continuous by `RegularSlice.closed_extend`,
   so the quotient avoids all nonidentity elements of this finite set
   when $a,b$ are sufficiently close to one. This is `near_difference`.
3. Consequently $zaz^{-1}=b$ near one. `RegularModel.rationalConjDomain_of_near`
   extends rationality to the entire first neutral centralizer. The result
   concerns the action on these points and does not assert $z\in G(F)$.
