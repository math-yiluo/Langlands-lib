# Diagonal regular coordinates for the complex Levi Cartan centralizer

For a compact Cartan in the identity component of the zero Levi, `ParabolicPair.complexLeviCartanBasis` chooses a basis of the ambient complexified algebra in which left multiplication by each complex Levi Cartan direction is diagonal. If the ambient group has connected real points, `ParabolicPair.exists_diagonal_complexLeviCartanBasis` gives diagonality for left multiplication by every unit in the complex Levi Cartan centralizer.

Write \(B\) for the complexified algebra, \(\sigma\) for the conjugate base change of the positive involution, and \(\tau\) for the complex trace of the left regular action. The Hermitian pairing on \(B\) is

\[
  \langle x,y\rangle = \tau(\sigma(x)y)+\overline{\tau(\sigma(y)x)}.
\]

On the diagonal this is the real trace of left multiplication by \(\sigma(x)x\). Positivity follows from `AlgebraInvolution.IsPositive.conjBaseChange` and the trace identity for restriction of scalars. Left multiplication by a \(\sigma\)-fixed Cartan direction is symmetric for this pairing. The fixed directions commute and span the complex Cartan directions by the results in `ParabolicLeviCartanLie`. Mathlib's internal direct sum of joint eigenspaces for commuting symmetric endomorphisms supplies a basis after choosing bases of those eigenspaces and reindexing. The eigenvector property extends to their complex span of operators by linearity.

Each centralizer element is an exponential of a complex Cartan direction by `ParabolicPair.exists_expUnit_eq_of_mem_complexLeviCartanCentralizer`. Applying the left multiplication matrix map to the exponential gives the matrix exponential of a diagonal matrix, whose entries are the exponentials of the diagonal entries.
