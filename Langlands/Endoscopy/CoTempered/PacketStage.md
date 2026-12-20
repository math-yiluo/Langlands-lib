# A stage of the maximal reduction on packet support

This construction specializes the reduction of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, §§1.10 and 6.2, to the local packet and the operators of `Classification.LocalIntertwining`. It uses the finite normalizer and the action hypotheses from `Classification.MultiplicativeActionStatement`.

## Representation models

`PacketCoordinates` takes a common field, a base key and conjugation data. Its block representations are those of the table at that key, assumed irreducible and distinguished by their classes and dimensions. A `Row` supplies co-temperedness of the appearing blocks in these coordinates, the component homomorphism on points with its prescribed values, and the determinant condition for the full even orthogonal group. `BlockData` requires compatibility of good parity across the Levi and conjugate self-duality of the general linear blocks in these coordinates.

`Row.level` uses the support of the packet as the type of irreducible labels. Occurrences and pairing values are unchanged. Every label produced by the induction data for a class in support belongs to the ambient support, by choosing any occurrence of the inducing class and using `preserves`. Thus `counts` restricts both label types without changing the bijection of occurrences. This permits the use of the induction `R.ind p c`, which is defined for every class $c$ in residual support.

## Operators and representatives

An `Action` consists of smoothness of the inflated Levi representations and actions of `p.Normalizer` on the actual section spaces. On each word the action must coincide with `R.selfMap`. `LiftData` specifies an involution in the parabolic which lies outside the identity component whenever the residual component has odd determinant in the full even orthogonal case. Its shift $e$ is this involution in that case and the identity otherwise. If $F$ is the extension, $A$ the normalized intertwiner and $\rho$ the inflated Levi representation, `LiftData.extension` and `LiftData.raw` use
\[
       F\circ\rho(e), \qquad f\longmapsto\bigl[g\longmapsto\rho(e^{-1}) (Af)(g)\bigr].
\]
The two shifts cancel in the product. These are factor coordinates for the same composite. At the identity Weyl element, once the unshifted extension is the residual character times the identity, they give the separate residual identities in `Presentation.Residual`.

`LiftData.stage` builds the presentation of `MaximalReduction` with these factors, the component homomorphism of `NormalizerGroup`, and the inclusions from the given splitting. Retractions make the inclusions injective, and applying each projection to a decomposition recovers its corresponding coordinate. The total sum identity supplies existence. Surjectivity of the word map transfers the evaluation and equivariance identities to every normalizer element.

## Statement

`PacketStageStatement` assumes `Normalized`, comprising the identity normalization, a natural and composable family on translates, and multiplicativity of the extensions, for every class in support. It states existence of an `Action`. For any such action with the above coordinates, lift, block data and splitting, it states generation by the specified generators, existence of residual data under `ResidualScalars`, and triviality of the permutations when there is at most one block. It also states existence of a `TowerModel` with word map `p.word` and identifies the flip of all blocks with the unique reflection in the one-block case. `ResidualScalars` is the extension formula at the identity Weyl element for every residual occurrence. No induction in stages or normalization for merged general linear blocks follows from this statement alone.
