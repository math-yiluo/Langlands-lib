# Power fibres and Weyl factors of separated block matrices

`KPContractingBlockGeometryStatement` is a matrix input for using the
character relation `IsKPCharacterLift` on a block embedding. It is stated
without proof for a characteristic-zero nonarchimedean local field and
positive integer `n`.

1. In every rank a regular semisimple matrix has finitely many `n`-th
   roots in the general linear group, each regular semisimple.
2. In a nonempty block shape let \(x_i\) be regular semisimple matrices
   and let the absolute values of \(a_i\in F^\times\) be strictly increasing.
   For all sufficiently large natural \(j\), write \(y_i=a_i^j x_i\).
   The block embedding \(g\) of \(y\) is regular semisimple, every `n`-th
   root of \(g\) lies in the block embedding, and
   \[
   \Delta(g)\delta_P(y)^{1/2}=\prod_i\Delta(x_i).
   \]
   Here \(\Delta\) is `kpWeylDiscriminantFactor` and the positive half
   modulus for the upper parabolic is `T.leviHalfModulus B` for
   `LocalFieldData.ofInstances`.

The first assertion comes from diagonalizing over an algebraic closure.
A root commutes with the matrix, hence acts on each eigenline by one of
finitely many scalar roots. Distinct eigenvalues give disjoint sets of
roots. In the second assertion successive blocks eventually have disjoint
spectra ordered by absolute value. Thus each eigenline lies in one block
and a commuting matrix preserves the blocks. For the discriminant, the
argument of `BaseChange.weylDiscriminant_eq_block_prod_inv_modulus` suggests
using the two ordered factors for each cross-block pair. If \(u\) is the
ratio of an earlier eigenvalue to a later one then \(|1-u|=1\) and
\(|1-u^{-1}|=|u|^{-1}\), giving the inverse modulus after multiplication.
Within a block scalar multiplication does not change eigenvalue ratios.
This formulation permits unequal absolute values inside each block.
