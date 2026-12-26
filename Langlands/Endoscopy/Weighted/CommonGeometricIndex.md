# The rational component index at a matching point

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, counts the surviving pairs over the rational class of
$\phi(y,X)$ just before (2). This module expresses the denominator
using the two subgroups of the rational Levi at a lift of any point
of the matching locus.

Write $i$ for the inclusion of the rational points of the Levi into
its geometric points. For a twisted point $x$ and a geometric
subgroup $V$, `IntegralMatching.rationalIndex` is
\[
  [i^{-1}(Z_M(x)):i^{-1}(V)].
\]
Here `B.centralizer x` computes the geometric stabilizer inside the
Levi. The application takes $V$ to be its `IsGeometricTorusPart`,
the divisible subgroup of finite index. In particular the formula
uses indices on rational points. It does not count geometric components.

`IntegralMatching.index_of_conjugate` starts with a rational lift $x$
in the coset of the origin whose image belongs to the rational Levi
orbit of a representative $k$. `DiagramRowRealization.connected`
supplies a lift $z$ of $k$ and its geometric torus part. The full
stabilizer at $k$ lies in the Levi by `DiagramClassEnumeration`.
Equivariance and injectivity of the rational chart on its coset then
identify this stabilizer with the image of $i^{-1}(Z_M(z))$.
The same realization identifies the connected subgroup at $k$.

Lift the rational conjugator through the chart's group homomorphism.
Faithfulness identifies $x$ with the conjugate of $z$. With the
right conjugation convention $z\mapsto g^{-1}zg$, both geometric
subgroups are transported by $c\mapsto g^{-1}cg$.
`IsGeometricTorusPart.unique` identifies the transported torus part
with every torus part at $x$. Pullback along $i$ commutes with
conjugation by a rational element. Invariance of relative index under
injective homomorphisms now identifies the displayed index with the
component divisor at $k$.

`CommonTwists.Refined.geometric_multiplicity` uses the representatives
of the row to find a lift for each matching point. Given an integral
matching, common twists and their refinement, let $h$ be the number
of surviving twists and $m$ the displayed index. The proof gives
$m\ne 0$. An empty fibre forces the entire ambient rational conjugacy
class to miss the hyperspecial coset. For a nonempty fibre of size $d$,
`CommonTwists.Refined.multiplicity` and the index comparison give
$dm=h$ and $d=h/m$.
