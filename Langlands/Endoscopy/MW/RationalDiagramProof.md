# Proof of rationality for strongly regular matches

First change the origin in a simultaneous expression to the distinguished
one using `Independent`. Apply `Coordinates` to express the target equation
in the ordinary chart. The conjugators stay unchanged. The regular model
extends to the algebraic closure by `RegularModel.geometric`. Thus
`regularTorusGraph` identifies the graph of these two conjugators with the
same relation for every simultaneous expression of this pair.

Next transport the expression and a point of its torus graph by $\sigma$.
Write the corrected square with source corrections $v,w$ and target
correction $z$. As in `NormGaloisProof` the new conjugators are
$wv\sigma(x)$ and $z\sigma(y)$. The origin changes by the prescribed
Galois action on the twisted centre, and $w$ fixes this new origin as
well. The simultaneous equations hold at the original pair since the
source point is rational and the target point is fixed. Apply the same
square to the parameter of the graph point. This verifies the two graph
equations for the transported point with the new conjugators.

Independence now puts the transported point in the original graph. Applying
the result to $\sigma^{-1}$ gives the reverse implication. Reordering the
witnesses yields the diagram criterion for `D` and for its nonemptiness.
