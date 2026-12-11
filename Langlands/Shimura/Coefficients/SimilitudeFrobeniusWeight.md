# Weil weights in algebraic representations of similitudes

`AlgebraicRepresentation.isWeilNumber_of_hasEigenvalue_similitude` takes a complex similitude \(g\) with multiplier \(q\), where \(q\) is a positive integer. In a faithful finite-dimensional module for the underlying algebra, \(g\) acts semisimply with Weil eigenvalues of weight one. In a finite-dimensional algebraic representation whose central scalar character is \(t\mapsto t^w\) on the ground field, every eigenvalue of \(g\) is a Weil number of weight \(w\) for \(q\).

The proof uses the spectral factorization of \(b^2\) for the `multiplierOneNormalization` \(b=\operatorname{scalar}(q^{-1})g^2\). Each parameter \(\lambda^2/q\) has weight zero because \(\lambda\) has weight one and the rational number \(q\) has weight two. The paired torus result and closure under products of commuting generators give weight zero for \(b^2\). The identity \(g^4=\operatorname{scalar}(q^2)b^2\) then scales these eigenvalues by \(q^{2w}\) using the algebraic extension of the central scalar character. The resulting weight is \(4w\) for \(q\), or \(w\) for \(q^4\). Power descent gives the asserted weight of \(g\).

This is the representation-theoretic weight transfer used after the Tate-module Frobenius comparison.
