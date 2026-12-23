# The connected split orthogonal plane

The case $m=0$ with $z^2=d$ in the quasi-split even orthogonal model has split rank one. There are no common cuts. Every special isometry preserves the zero space and hence both completions by `stabilizes_completion`. Accordingly `SplitPlane.flag_top` gives the whole group for every standard flag.

In the wing frame the generic exponents are $1,-1$. Computing both entries in `SplitPlane.generic_eq` identifies the generic cocharacter with the one attached to the terminal line. The dynamic parabolic therefore contains every rational point. Density over the local field, applied to the identity morphism and the closed parabolic immersion, proves the equality with the whole group on all test schemes.

The standard parabolic for the empty set of simple relative roots is this dynamic parabolic. Order reflection for standard parabolics now puts every simple relative root in the empty set. `SplitPlane.no_roots` thus gives the stronger count needed for `SplitPlane.standardFlags` with no indices. `SplitPlane.rationalParabolics` and `SplitPlane.normalizedComparison` specialize the connected constructions to this limiting case of the AGIKMS Appendix C.1 model. `SplitPlane.parabolic_iff` states explicitly that the only rational parabolic on points is the full group.
