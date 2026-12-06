# Finite-dimensional matrix representations

`FiniteMatrixRepresentation n` records an action of the units of \(M_n(\mathbb C)\), a Lie action of \(M_n(\mathbb C)\), continuity of every matrix coefficient, and a differential identity at the identity. The identity tests curves whose matrix entries differentiate to \(X\) and whose inverse entries differentiate to \(-X\).

The natural column action differentiates to left multiplication by \(X\), and the inverse transpose action differentiates to left multiplication by \(-X^{\mathsf T}\). These assertions follow by differentiating each entry of the matrix-vector product. The tensor product differentiates to the sum of the actions on its two factors by the scalar bilinear product rule.
