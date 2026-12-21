# The domain of a test function with central character

James Arthur, *A stable trace formula I. General expansions*, §1,
pp. 12–14, defines \(G(\mathbb A)^Z\) and \(G_V^Z\) by a condition
on the logarithmic height. For a global \(K\)-group use the component
convention of §4, pp. 53 and 56.

On a global component \(G_i\), the height has values in
\[
   \mathfrak a_{G_i}=\operatorname{Hom}_{\mathbb Z}(X(G_i)_F,\mathbb R).
\]
`GlobalCentralTorus.heightImage` is the image of
\(\mathfrak a_Z\to\mathfrak a_{G_i}\) dual to restriction of rational
characters along the given central embedding. `adelicDomain` takes its
inverse image by `AdelicGroupPoints.characterLogHom`, the logarithm of
the adelic norm of each character.

At a place \(v\), `ComponentLocalization.toPlacePoints` undoes the chosen
local identification and expresses the resulting point in the coefficient
model over \(F_v\). `GlobalKGroup.localHeight` applies the adelic height
after insertion at \(v\) with all other coordinates equal to the identity.
Thus `height` adds the heights over the finite set \(V\), using the
multiplicative notation for the additive dual. `componentDomain` is the
inverse image of the same central height range under this map.

`domain` passes from a tuple \(j\) of local indices to a global lift
\(i\) and transports the subgroup back along the equality of indices.
For the global test spaces \(V\) contains the archimedean places, so
`GlobalKGroup.oneToOne` guarantees uniqueness of this lift. The definition
uses a chosen lift for other finite sets without asserting independence.
`Domain` and `AdelicDomain` take the disjoint unions over the corresponding
indices.
