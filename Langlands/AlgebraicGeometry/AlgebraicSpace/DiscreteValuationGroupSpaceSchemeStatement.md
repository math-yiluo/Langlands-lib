# Smooth separated group algebraic spaces of finite type over a DVR

`Langlands.AlgebraicGeometry.AlgebraicSpace.DiscreteValuationGroupSpaceSchemeStatement`
states scheme representability over the spectrum \(S=\operatorname{Spec} V\) of a
discrete valuation ring. The input is an fppf sheaf \(H\) on schemes over \(S\)
whose underlying presheaf is isomorphic to a functor valued in groups. The
group operations and their naturality thus define a group object on \(H\).

The hypotheses are `IsAlgebraicSpace S H` and `IsClosedImmersion (Limits.diag H.obj)`,
and the existence of an étale surjective scheme atlas \(U\to H\) for which \(U\to S\)
is smooth and quasi-compact. The diagonal condition expresses separatedness. The
atlas expresses smoothness by étale locality, and its quasi-compactness over the
affine base gives finite type together with local finite type.

The conclusion gives a scheme \(P\) over \(S\) representing the presheaf `H.obj`.
The structure morphism \(P\to S\) is smooth, separated and quasi-compact. For a
represented presheaf the space diagonal corresponds to the scheme diagonal, and
the atlas induces an étale surjection \(U\to P\). These comparisons give the
three scheme properties from the hypotheses on \(H\).

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §6.6, Corollary 3
(printed p. 164, PDF p. 171). The corollary gives scheme representability for
smooth separated group algebraic spaces of finite type over a Dedekind scheme.
Here the base is the Dedekind scheme \(\operatorname{Spec} V\).
