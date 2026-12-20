# The standard summand in the sorted induction

`MainDiagram.SortedModel` gives coordinates for the top of the diagram of
AGIKMS, Theorem 6.5.1, p. 114, using the decomposition in the proof of
Lemma 6.4.3, pp. 112–113. The construction applies to a parabolic model
with Levi $H\times G_{\mathrm{res}}$. In the application $H$ is the product
of the general linear groups of the ordered positive segments and $\rho$
is their external tensor product on $U$.

## The selected summand

Write $Y$ for the middle representation and take a split pair
$\tau\xrightarrow{\iota}Y\xrightarrow{\mathrm{pr}}\tau$. The standard
module comes with an equivalence to the normalized induction of
$\rho\boxtimes\tau$. The full induction `P₂` uses $\rho\boxtimes Y$.
`residualMap` tensors an intertwiner on the second factor with the
identity, pulls it back to the parabolic, twists by the half modulus
and induces. `into` and `out` use this operation on $\iota$ and
$\mathrm{pr}$ together with the equivalence of the standard module.
`leftInverse` checks the retraction on values of sections using
$\mathrm{pr}\circ\iota=1$.

## Decomposing the sorted operator

`Decomposition` takes the normalized map to the Weyl translate and
its identifying extension as a `ParabolicModel.Operator`. It requires
the resulting self-map to factor as the induced middle operator followed
by an ordered product of positive-exponent pieces. The list is in
composition order, with the rightmost factor applied first.

Each `Piece` has its own parabolic model and operator, intended for the
general linear group of the corresponding exponent. In a faithful view
of the full induction the piece acts on values by the operator tensored
with the identity on an auxiliary space. `Piece.trivial` uses this rule
and injectivity to pass from an identity on the smaller induction to an
identity on the whole top row. These models allow general groups.
Identifying the pieces as GL operators to which Theorem 3.5.1 applies,
the individual identities and the product formula are inputs.

`Decomposition.maps` takes the vertical map of a column and a paired
map on the maximal induction. It uses the self-map of the sorted
operator for the top. Given the identities on the smaller inductions,
`Decomposition.stages` constructs `StarMaps.TopStages`. Induction on
the list removes all the positive-exponent pieces. Section evaluation
then gives the action $1_U\otimes T_{\mathrm{mid}}$ on every vector and
the inclusion $1_U\otimes\iota$ on the selected module. The scalar
action on $\iota(\tau)$, the even-length identity for the middle
operator and the image of the vertical map remain separate hypotheses
of `SelectedStandardStatement`.
