# The real split-centre decomposition for the Kottwitz section

`splitCentreContinuousEquiv` identifies the actual real point group with the
product of the positive real scalars and the norm-one group. Its inverse
uses `scale`, given by \(\sqrt{|\nu(g)|}\), and `normalized`, which divides
out that scalar. The square-root factor is multiplicative. It recovers the
original scalar on the positive centre and takes value one on the norm-one
group, proving uniqueness of the decomposition. Centrality of the scalars
gives the multiplicative structure of the equivalence.

Continuity follows in the original module, unit group and subtype topologies.
The multiplier, absolute value and square root make the real value of
`scale` continuous. Its inverse is continuous since the value is positive.
The scalar point map uses the continuous real algebra inclusion on units and
the square of the multiplier coordinate. Multiplication and inversion then
give continuity of the normalized representative and of the factorization.

`extendFromNormOne` gives the function extension prescribed by positive
split-centre covariance. On the section the extension has the original
values. Each `TestFunction` agrees pointwise with the extension of its
restriction, by applying the given covariance at the two factors. These
extension identities concern values and covariance.

The positive centre and covariance are those of R. Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), opening of §3, printed p. 658 (PDF p. 6).
[Original article](https://doi.org/10.1007/BF02100620)
