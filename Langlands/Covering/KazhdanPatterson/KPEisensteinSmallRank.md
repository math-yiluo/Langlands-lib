# Kazhdan–Patterson continuation in ranks zero and one

`KPEisensteinSmallRankContinuation` states the continuation properties
for `Subsingleton (Fin r)`, so \(r\) is zero or one.
`kpEisensteinSmallRankContinuation` proves this proposition for the
indicated covering data and any adelic measure.

The proof first evaluates the coordinate intertwining integral for the
identity permutation in arbitrary rank. Its index set is empty, the product
measure has mass one, and the column lifts and the rational permutation
lift are all the identity. Thus `borelIntertwiningIntegral_one` gives the
value of the section itself.

In ranks zero and one, every rational matrix is diagonal and every
permutation is the identity. The rational Borel coset space consists of
one point, and rational torus invariance identifies the Eisenstein sum
with the section. The zero-sum parameters consist of the origin, at
which the flat family equals its original section. The Eisenstein and
intertwining values there are constant in the parameter and the Weyl
equations are identities. `kpEisensteinContinuationProperties_of_zeroSum`
then gives the continuation on the full parameter space.

This is the degenerate-rank calculation for the series and intertwining
operators in Kazhdan and Patterson, *Metaplectic forms*, §II.1, pp. 109–111.
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)
