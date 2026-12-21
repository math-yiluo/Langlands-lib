# Two orthogonal walls and the connected Levi

Fix a real root triple with a theta-stable Cartan and compact inverse Cayley
Cartan $T$. Write $\beta$ for the inverse Cayley root, and let $Q$ have the
split part of the original Cartan. Suppose $\{\beta\}\cup S$ is a positive
system and $\gamma\in S$ is orthogonal to $\beta$. Write $L$ for the map
`wallLeviConnectedParameter`.

`wallLeviConnectedPositiveRoots_eq_image` expresses the connected Levi
chamber as the image under $L$ of the roots in $S$ orthogonal to $\beta$.
`wallLeviConnectedPositiveRoots_reverse` shows that replacing $\gamma$ by
$-\gamma$ in $S$ replaces $L\gamma$ by $-L\gamma$ in that chamber. Indeed,
filtering for orthogonality keeps both signs. On the filtered set the
roots vanish on the inverse Cayley normal, so `wallLeviForm_injOn` and
the Cartan form equivalence for the identity component give injectivity.
This justifies deleting the image of the root. Linearity gives the image
of its negative.

`twoWallChamber` records two sign choices. The first keeps or reverses
$\gamma$ in $S$. After adjoining $\beta$, the second keeps or reverses
$\beta$. In each choice `true` means keep.

`exists_fourLimits_of_innerPair` concerns a connected group satisfying
`IsConnectedRealPoints`. Assume the split inclusion, closed chamber,
unitarity, imaginary exponent and vanishing on the outer split part of
`exists_adjacentSum_of_innerInduction`. Assume the transported coefficient
has the component extension model with scalar `wallResidualSign` at the
outer wall. Take a compact-regular wall parameter $\lambda$ for $\beta$
with $\beta\notin S$ and suppose $\gamma$ is simple and singular too.
Suppose the inner connected induction is an orthogonal sum of two unitary
limits at $L\lambda$ for the connected Levi chamber and its reversal at
$L\gamma$. Then the original induction is an orthogonal sum of four
irreducible unitary fine limits at $\lambda$, labelled by `twoWallChamber`.
The indices count summands with multiplicity.

This is a consequence of `CayleyInnerWall` and `CayleyOrthogonalReversal`.
The chamber identity identifies the second inner limit, while
`IsCompactRegularWall.reverse` and `wallResidualSign_reverseWallRoot`
supply its outer wall conditions with the same scalar. Applying the inner
induction theorem gives two outer terms for each inner term.
