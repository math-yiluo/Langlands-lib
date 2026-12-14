# Evaluation into the double Cartier dual

For a finite commutative group scheme $T$ killed by a power of $p$ over a field $k$, `schemeEvaluation` maps $T$ to its double Cartier dual. On the spectrum of the Hopf algebra $A$ of $T$, use the inverse of the algebra bidual isomorphism. The second map of spectra comes from dualizing the comparison of $A^*$ with the actual Hopf coordinates of $T^D$.

Full faithfulness of the Hopf spectrum functor identifies the coordinate pullback of this composite with `bidualCoordinates`. In characteristic $p$ over a perfect field this makes the induced map on primitive covectors equal to `primitiveBidual`.

On an arbitrary test scheme the evaluation identity follows from `schemePairing_dualMap` applied to the coordinate comparison and `schemePairing_bidual` applied to $A$. The coordinate isomorphism cancels its inverse on the test point. Since the evaluations after all restrictions distinguish dual points, the evaluation identity implies naturality and the triangle identity $T^D\to T^{DDD}\to T^D$ by adjunction for dual morphisms.
