# The action on a line of unramified twists

For the compact model used in specializing the intertwining operators
of AGIKMS v3, §§1.7–1.8 and Theorem 1.8.1, one needs regularity of
right translation as the inducing parameter varies. This module derives
it for an analytic curve through the space of unramified twists.

`LeviParabolic.HeightData` consists of a compact open subgroup \(K\),
the factorization \(G=P K\), and triviality of the lattice-valued
homomorphism \(H\) on the Levi projections of \(P\cap K\).
`HeightData.picture` uses `unramifiedFlat` to extend any section to
the entire parameter space and restricts the extension to the curve
\(s(z)\). This identifies the fibers through restriction to \(K\).

For fixed \(g\), the Iwasawa height of \(kg\) is locally constant in
\(k\) because the height is right \(K\)-invariant and \(K\) is open.
Its range on \(K\) is finite by compactness. For a flat extension \(F\)
the value \(F_{s(z)}(kg)\) differs from \(F_{s(0)}(kg)\) by the
unramified character at that height with parameter \(s(z)-s(0)\).
Each of the finitely many resulting scalars is analytic at zero if the
coordinates of \(s\) are analytic there. The character uses the exponential
and real logarithm convention of `unramifiedCharacter`.

`CompactTesting.regular_of_levels` splits a function on a finite set
of levels into pieces supported on single levels. A linear left inverse
of the injective restriction map sends the resulting expansion back
to the section space. The individual pieces need not belong to the
image of restriction. This proves `HeightData.regular`, the
`FlatPicture.RegularAction` condition at zero.
