# Transport of a common geometric diagonalizer

Let \(E/F\) be a field extension and \(i:M_E\simeq N\) a group
isomorphism. The map `GeometricLie.stageLie` sends a Lie vector of
\(M\) with coefficients in \(E\) to the corresponding rational Lie
vector of \(N\). On vectors extended from \(F\) this agrees with
`scalarLie`.

For compatible coefficient fields \(K/F\), \(L/E\) and an
\(F\)-embedding \(j:K\to L\), `stagePoint` applies \(j\) to a point
of \(M(K)\), views it on \(M_E\) and applies \(i\). It intertwines the
adjoint actions under `scalarTangent`. This follows from naturality of
the adjoint action under each of the three maps. If a vector over
\(E\) agrees over \(L\) with the image of a vector over \(K\), then
`stageLie_extend` identifies its extension in \(N\) with the transported
vector. This is naturality of the tangent base change equivalence.

Now take \(K,L\) to be the respective separable closures, identified
by \(j\), and suppose the local Levi tori are aligned compatibly with
\(j\). The transport takes diagonal vectors of \(X\) to diagonal vectors
of \(Y\) whenever \(j(X(\chi))=Y(\chi)\) for every character \(\chi\).
To see this, use compatibility with the torus inclusions and evaluate
the toral vectors on all characters using `toralCoordinate.scalar`.

Consequently `TorusAlignment.diagonalizes_base` and
`LocalLevi.RealizesDiagonal.diagonalizes` give the same explicit
diagonalizer `stagePoint` for a scalar extension and for a nearby
representative constructed using the original diagonalizer. For the
second assertion the original coordinates are the pullback of the
nearby coordinates along the closure identification of the stage.
