# The affine Springer fibre as a closed subfunctor

`Langlands.GroupScheme.Loop.SpringerClosedStatement` gives the closed
immersion and strict ind-representability assertions in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 3.2.1,
p. 40. It treats the extension condition for an arbitrary affine scheme
with group action over the disc. In the Lie
algebra case the reference section is the chosen integral element.

For any coefficient ring, an affine group over the disc and an affine
target, the inclusion `D.fibre.ι` is a closed immersion on affine tests.
Thus, given a framed torsor over \(A[[t]]\), there is an ideal \(I\) of
\(A\) such that the section extends after a change \(A\to B\) exactly
when \(I\) maps to zero. This tests all coefficient algebras, including
nonreduced ones.

For a finite extension \(K/k\) of finite fields and a reductive group
over \(K[[t]]\), the statement also gives closedness after evaluating on
\(K\otimes_k A\), as in §3.1. It gives projective presentations of both
functors over \(k\), with closed transition maps. The inclusion is
realized on the points of each stage by a closed immersion into the
corresponding Grassmannian stage. The separate assertion about local
finite type of the reduction lies outside this statement.
