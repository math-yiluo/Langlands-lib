# Maps on root subgroups and corrected representatives

For split pinnings over fields $K,k$ with an isomorphism $\varphi:K\to k$,
`RootPointMap` consists of a homomorphism of rational point groups and a
bijection on root indices. The bijection matches simple roots and preserves
the Cartan pairings. The homomorphism carries each root subgroup into the
corresponding root subgroup on rational points and sends the coroot at $t$
to the matched coroot at $\varphi(t)$. These data compose by `trans`.
This formulation allows a projection with central kernel and a change of
coefficient field to enter the same computation.

The bijection respects reflections. The reflection formula expresses the
pairing of the reflected root against each coroot in terms of the original
pairings. This determines the reflected root since mutual pairings of two
force equality. Positivity follows by induction using simple reflections.
Reflection in a simple root preserves the sign of every root other than that
root and its negative, and the two exceptional cases are matched by the
bijection. In particular the negative simple root subgroups correspond, so
`images` supplies `SimpleRootImages` for each simple root.

`adjust` precomposes the homomorphism by conjugation by a point of the source
torus. This preserves the coroot identity. Over algebraically closed fields
of characteristic zero `exists_adjustment` applies the simultaneous rescaling
of `OrdinaryRootScaling` to identify the simple positive points with those
of the specified target Kostant root maps.

Given such an adjustment in target characteristic zero, `correction` constructs
a `CorrectionMap`. It takes the constant affine point of the adjusted image.
`constant_coroot` identifies its values on coroots, and `map_tits` followed by
`simpleLift_eq_wordPoint` gives equality on the simple Tits representatives.
