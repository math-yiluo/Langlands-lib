# Restricting the ambient exponential chart

`Langlands.Endoscopy.SplitBC.splitExponential` proves
`SplitExponentialStatement`: for \(G=\mathrm{Sp}_{2n}\) or split
\(\mathrm{SO}_{2n+1}\) over a nonarchimedean local field \(F\) of
characteristic zero, the ordinary matrix exponential restricts to a local
homeomorphism from a neighborhood of zero in the Lie algebra
\(\mathfrak g=\{X : X^tQ+QX=0\}\) onto a neighborhood of the identity in
\(G(F)\), and the product law in these coordinates has the quadratic and
cubic ball estimates of `QuadraticChart` with one constant \(D\ge1\).

## The ambient Banach algebra

Give \(F\) the norm `LocalGalois.localNormedField F`; its topology is the
given topology of \(F\) by definition
(`LocalGalois.localNormedField_topology`), and the
norm is ultrametric and complete. The maximum of the entry norms on
square matrices is ultrametric and submultiplicative
(`UltrametricMatrix.norm_mul_le`), so the matrix algebra is an ultrametric
Banach algebra over \(F\). The private instances of the module record this
normed ring and algebra structure and its completeness; they are local to
the proof.

## Restricting the chart to the group

`HarmonicAnalysis.UnitConjugation.exponentialChart` gives a local
homeomorphism \(e\) of the matrix algebra with \(0\) in its source, equal
to \(X\mapsto\exp X-1\) everywhere and with source inside the ball of
convergence of the exponential series. The Gram matrix \(Q\) (`gram`) is
invertible by `gramUnit`. Restrict the source of \(e\) to an open
neighborhood \(V\) of zero on which

- \(-X\) and \(Q^{-1}X^tQ\) lie in the source of \(e\), and
- \(\det(\exp X)\ne-1\).

The first two conditions hold near zero by continuity of negation and of
\(X\mapsto Q^{-1}X^tQ\). The last holds by continuity of
\(X\mapsto\det(\exp X)\), since \(\det(\exp 0)=1\ne-1\) in
characteristic zero.

For \(X\) in the restricted source, the exponential formula for commuting
arguments in the ball of convergence gives
\(\exp X\exp(-X)=\exp(-X)\exp X=1\), so \(\exp X\) is invertible. The
isometry equation \((\exp X)^tQ\exp X=Q\) is equivalent to
\((\exp X)^tQ=Q\exp(-X)\), that is to
\(Q^{-1}(\exp X)^tQ=\exp(-X)\). The exponential commutes with transposition
and with the algebra automorphism given by conjugation by \(Q^{-1}\), so
this reads
\[
 \exp(Q^{-1}X^tQ)=\exp(-X).
\]
Both arguments lie in the source of \(e\), on which \(\exp\) is injective,
so this is equivalent to \(Q^{-1}X^tQ=-X\), the Lie algebra equation
\(X^tQ+QX=0\).

The group of the statement (`points`) consists of the matrices preserving
the form, with determinant one in the odd orthogonal family. Taking
determinants in the isometry equation gives \(\det(\exp X)^2=1\), and the
condition \(\det(\exp X)\ne-1\) then gives \(\det(\exp X)=1\). Hence, for
\(X\) in the restricted source, \(\exp X\) lies in \(G(F)\) exactly when
\(X\) lies in \(\mathfrak g\).

## Pulling back along embeddings

The inclusion \(X\mapsto X\) of \(\mathfrak g\) in the matrices and the map
\(g\mapsto g-1\) from \(G(F)\) to the matrices are topological embeddings.
A local homeomorphism of the ambient space whose values on its source lie
in the image of the second embedding exactly at the points of the image of
the first restricts to a local homeomorphism between the two subspaces
(the private lemma `lift_chart`). The equivalence of the previous section
is this condition for the restricted chart. The resulting local
homeomorphism from \(\mathfrak g\) to \(G(F)\) has \(0\) in its source and
sends \(X\) to \(\exp X\); in particular it sends \(0\) to \(1\).

## The half-commutator and the ball estimates

For \(X,Y\in\mathfrak g\) one has \((XY)^tQ=QYX\). Subtracting the same
formula with \(X\) and \(Y\) exchanged shows that \(XY-YX\) lies in
\(\mathfrak g\), so \(c(X,Y)=\tfrac12(XY-YX)\) is a biadditive map
\(\mathfrak g\times\mathfrak g\to\mathfrak g\).

Finally `Tempered.exponentialProduct` is applied with the ultrametric
Banach algebra of matrices, the inclusion of \(\mathfrak g\) as the
additive embedding, the inclusion of \(G(F)\) in the matrices as the
injective monoid homomorphism, the chart just constructed and \(c\). It
gives \(D\ge1\) such that `QuadraticChart` holds on the pulled-back balls
of radii \(r\), \(Dr^2\) and \(D^2r^3\) for all sufficiently small
positive \(r\). These pulled-back balls are by definition the balls
`lieBall` of the statement.
