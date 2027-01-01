# Chamber comparison on a paired principal cut

`PrincipalCuts.PairedCutStatement` gives the geometric chamber conditions
used by `PinnedChambers.ofModels` in the odd orthogonal, symplectic and
even orthogonal families. This is an internal reduction for the comparison
of principal Levi terms in Xu (2017), Appendix A, pp. 946–950, (A.2) and
Proposition A.1. The Weyl labels are those of `LocalPrincipalSigns`.
The argument uses geometric matrix coordinates and does not identify the
labels with double cosets independently of that model.

## Ambient coordinates

`PairedAction` uses one representation on each side of the given norm
chart. The GL representation is onto in the dimension of the dual kind
and intertwines the pinned inverse transpose. The ordinary representation
has image `ordinaryMatrices`. At corresponding points of the pinned tori,
including the origins, both values are diagonal. The ordinary diagonal is
paired and the absolute values on the left equal the absolute values of
the ratios of opposite GL entries with the left entry in the numerator.

For each Galois element a norm-preserving field homomorphism acts on
coefficients. On the ordinary side this is followed by conjugation by
`weylBasis` for the specified Boolean. The value `true` occurs for some
Galois element exactly in the nonsplit even family. These are hypotheses
on the representations. The statement does not construct them for a
particular group scheme.

## The comparison

Take a reflection-stable cut, identifying the index degree with the dual
dimension. Use its GL block shape and weights `cutWeight`. On ordinary
coordinates form the paired profile of the left GL weights and group
consecutive equal values. For each Weyl label take the ordinary basis of
`LocalPrincipalWeylOrientations`. Assume that the geometric Levi images
are precisely the inverse images of the block diagonal groups in the
indicated bases and that the base changes of the shifts belong to the
geometric Levi images.

The conclusion gives weight matrices with GL value $\rho(p)\rho(\theta p)$
and ordinary values given by the representation in the indicated bases.
The ordinary block weights recover the paired profile coordinate by
coordinate. For every unit of norm below one fixed by the coefficient
maps, these matrices satisfy the descent condition and their chambers
are geometric. An ordinary geometric point enters at most one label.
`NormChambers` compares GL entry with entry at some ordinary label on the
pinned tori when the ordinary point is geometrically conjugate to a strong
rational point. For an empty family this excludes GL entry there.

The comparison uses `CutWeightsStatement`, `WeylOrientationsStatement`,
`PairedNormStatement`, `NonsplitNormChambersStatement` and the matrix
chamber criterion. Realizing the Levi models and the ambient actions,
and comparing measures and transfer factors, remain separate inputs to
the principal transfer identity.
