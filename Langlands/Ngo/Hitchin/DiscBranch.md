# An integral branch over a coordinate disc

`Langlands.Ngo.Hitchin.DiscBranchStatement` concerns a finite flat map
`p : Z ⟶ X` of smooth curves of relative dimension one over a field `k`, with
`X` proper. Take a coordinate disc `d` at a point `v` of the exceptional
support of a commutative group scheme and a closed point `y` above `v`.

There is a finite extension `F` of `k((t))` with compatible `k[[t]]`-algebra
structure such that the integral closure `A` of `k[[t]]` in `F` is local.
There is a map from `Spec A` to `Z` taking its closed point to `y`, compatible
over `X` with the map to the disc. Its lift to the pullback of `Z` to the disc
is both an open immersion and a closed immersion.

This is a geometric step in the use of local branches for Ngô's component
calculation in Proposition 4.10.3 (published edition, pp. 72–73) and its
application on strata in §5.5. The statement isolates the branch before
introducing a deck group or imposing a tameness condition.
