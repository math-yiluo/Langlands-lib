# The real positive definite matrix cone

`PositiveMatrix n` represents a positive definite real matrix by a matrix unit. The map
`PositiveMatrix.congr g` acts by $A \mapsto gAg^T$. The spectral real power of a point gives its
positive square root and the normalized matrix $A^{-1/2}BA^{-1/2}$. The function
`PositiveMatrix.logDistance` takes the Frobenius norm of the logarithm of this normalized matrix.
The normalized matrices before and after a simultaneous congruence are orthogonally conjugate.
Lean proves this with the orthogonal factor $(gAg^T)^{-1/2}gA^{1/2}$ and uses the trace of
$MM^T$ to prove Frobenius norm invariance.

`PositiveMatrix.segment` applies congruence by $A^{1/2}$ to the real powers of the normalized
matrix. The Frobenius norm of the logarithm of this symmetric matrix agrees with the eigenvalue
expression for distance in equation (2.9), since $A^{-1/2}BA^{-1/2}$ is similar to $A^{-1}B$.
See Maher Moakher, *A Differential Geometric Approach to the Geometric Mean of Symmetric
Positive-Definite Matrices*, SIAM J. Matrix Anal. Appl. 26 (2005), 735–747, §2.3,
printed pp. 738–739, for the congruence action and geodesic parametrization.
[Published paper](https://doi.org/10.1137/S0895479803436937)
