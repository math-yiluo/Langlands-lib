# Local tests for character descent

Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of Proposition
4.10.3, pp. 72–73, compares local exact sequences with the global boundary
and takes the intersection of the inverse images on duals. This module
proves the intersection step for characters with values in any commutative
group. It concerns points of dual groups.

`BoundaryComparison` expresses the compatibility needed at one branch.
Write `N` for the cocharacters, `P` for the global neutral components,
`q` for their map from `N`, and `b` for the global boundary from a fibre
component group `C`. Locally, `δ` maps a group `T` to the neutral group `H`
and its image is the kernel of a surjection `p` to the full group `G`.
The labels `c` cover `C`, and the local cocharacter map `l` covers `H`.
Whenever `l(n) = δ(t)`, the global class `q(n)` must be `b(c(t))`.
This formulation allows the two models of the fibre components to differ.

`BoundaryComparison.dual` shows that a character of `P` kills the range of
`b` exactly when its restriction along `q` factors uniquely through `p ∘ l`.
Indeed, the kernel of this composite consists of lifts of boundary values.
Every label occurs, and the compatibility identifies the global class of
each lift. The proof descends homomorphisms by `MonoidHom.liftOfSurjective`.

For a neutral inclusion under the hypotheses of `NeutralBoundary`,
`descends_iff_boundaries` uses surjectivity of the global component map and
`ker_eq_iSup`. It tests descent on each individual boundary. Given comparisons
at branches covering the exceptional set, `dualImage_iff` applies the local
criterion to a neutral character restricting to the specified character of
`N`. This gives the intersection of the neutral dual image with all local
full dual images, even if multiple branches lie over the same point.
Geometric comparison of the classes and the local exact sequences are
inputs to this implication.
