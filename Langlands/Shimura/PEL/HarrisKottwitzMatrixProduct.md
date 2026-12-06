# The signature unitary product and its Haar measure

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, §1, pp. 654–655, identifies the real points of the
multiplier-one group with a product of unitary groups with general signatures.
For \(n>0\), `harrisArchimedeanInvolution` uses the signatures in Harris and
Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, §I.7,
Lemma I.7.1, pp. 52–53, with the sign of the Hermitian form reversed. The
distinguished factor has signature \((n-1,1)\), and the other factors are
positive definite. The matrix construction allows any index type with
decidable equality and a distinguished index \(d\). For \(n=0\) the matrix
groups are trivial. The kernel of projection to the factor at \(d\) is
`harrisMatrixCompactComplement`, the subgroup with identity coordinate at \(d\).

The inclusion of the distinguished factor commutes with the kernel since they
have disjoint coordinate support. The kernel is closed by continuity of
projection. It is contained in the compact testing subgroup
`harrisUnitaryCompact` because its coordinate at \(d\) is the identity.
Consequently the kernel is compact. Multiplication defines the continuous
group equivalence `harrisMatrixUnitaryProductEquiv`. Its inverse sends \(g\)
to its distinguished coordinate and the element obtained by multiplying \(g\)
on the left by the inverse of that coordinate's inclusion. The inclusion and
projection preserve the respective compact testing subgroups, so every element
of `harrisUnitaryCompact` factors with its distinguished coordinate in the
distinguished compact testing subgroup.

`HarrisMatrixUnitaryProductMeasureStatement` says that the pushforward of the
product of two Haar measures along this equivalence is Haar on the signature
matrix group. A complex function is in \(L^2\) for the pushed-forward measure
exactly when its pullback by multiplication is in \(L^2\) for the product
measure. The Lean proof applies Mathlib's Haar transport for continuous group
equivalences and the change-of-variables lemma for `MemLp` under measurable
equivalences. The one-place matrix unit group is second countable by its
embedding into pairs consisting of a matrix and its inverse, which supplies
the product Borel structure for the change of variables.
