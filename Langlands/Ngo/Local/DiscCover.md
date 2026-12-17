# Two descriptions of the cameral cover over a disc

This is the change of coefficients needed to use the normalized cameral
description in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.8, pp. 48–49, with a characteristic parameter over an extension \(K/k\).
Write \(B_k\) for the toral algebra, \(A_k\) for its Weyl invariants,
and \(S=K[[t]]\). Let \(a:A_k\to S\) be a \(k\)-algebra homomorphism.

`discCoverMap` is the \(S\)-algebra map
\[
  S\otimes_{A_k} B_k \longrightarrow S\otimes_{A_K} B_K,
  \qquad s\otimes x \longmapsto s\otimes x_K,
\]
where the right hand side uses `extendArc a`. The restriction formula for
`extendArc` makes the map well defined. Equivariance follows on pure tensors
from `toralScalarMap_action`. To prove surjectivity, write a function in
\(B_K\) as a sum of scalar multiples of functions from \(B_k\) using
`toralAlgebra_scalarExtension`. On each summand the scalar moves to the
left tensor factor through \(A_K\).

For a reduced root datum with finite root set, finite free lattices, a
base and good characteristic, `toralCoverFree` gives bases on the two
sides after pullback with the same finite index set. The resulting linear
equivalence supplies an injection in the same direction as the surjection,
so the Orzech property gives `discCoverMap_bijective`. Finally each
test algebra preserves the algebra isomorphism under tensor product.
`FixedWeil.coverMapHom_bijective` on the equivariant characters gives
`discCoverIso`, the natural isomorphism of fixed Weil point functors.
