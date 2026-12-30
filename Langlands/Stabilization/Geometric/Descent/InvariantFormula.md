# Descent of a natural formula on affine schemes

Let \(X,Y\) be affine schemes over a field \(F\) of characteristic zero.
An `InvariantFormula` assigns a \(Y\)-point to an \(X\)-point on every
test scheme equipped with a map to \(\operatorname{Spec}\bar F\).
It is natural under pullback and unchanged when the map to the
algebraic closure is composed with a Galois automorphism.
`exists_hom` represents such a formula by a morphism \(X\to Y\)
over \(F\). This is a convenient form of affine Galois descent for
[comparisons of pure forms](PureTransportMaps.md).

First evaluate at a point over an \(F\)-algebra \(A\), after changing
coefficients to \(\bar F\otimes_F A\). Naturality and invariance make
the result fixed by conjugation on the first tensor factor. Each of
its affine coordinates therefore comes from \(A\) by
[descent of fixed tensors](../../../Algebra/GaloisAlgebraDescentInfinite.md).
The [affine point lifting construction](../../../GroupScheme/IntegralModel/IntegralPointDescent.md)
assembles these coordinates into a point over \(A\).

Now use the coordinate ring of \(X\) and its universal point.
The resulting \(Y\)-point gives the desired morphism.
The [tensor product square](../../../AlgebraicGeometry/DvrStableNormalization/SpecTensorSquare.md)
is a pullback, so any test point together with its map to the algebraic
closure factors through the extended universal point. Naturality proves
the evaluation formula on such tests, including nonaffine ones.
