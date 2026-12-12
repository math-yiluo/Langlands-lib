# The exponential metric increasing inequality

`PositiveMatrix.norm_log_sub_le_logDistance` bounds the Frobenius norm
$\|\log B-\log A\|_F$ by the affine-invariant distance formula
$\|\log(A^{-1/2}BA^{-1/2})\|_F$.

The proof first bounds the logarithm difference by
$\|A^{-1/2}(B-A)B^{-1/2}\|_F$. In orthonormal eigenbases for $A$ and $B$ on the
left and right respectively, entries of the two differences share the same
change-of-basis coefficient. Their scalar factors satisfy
$(\log b-\log a)^2\le (b-a)^2/(ab)$ for positive $a,b$. Lean derives this
inequality from the real hyperbolic sine bound and sums over the entries.

The norm of the normalized difference is invariant under congruence, since
normalization changes the matrix by orthogonal factors on the left and right.
The proof sums the finite-step bounds over equal subdivisions of the
positive-power segment. For a subdivision of width $\delta$, each bound
reduces to $\|C^{\delta/2}-C^{-\delta/2}\|_F$ with $C=A^{-1/2}BA^{-1/2}$.
Dividing by $\delta$ and taking the limit at zero gives $\|\log C\|_F$ by the
derivative of the matrix exponential along a line.

Rajendra Bhatia, *On the exponential metric increasing property*, ISI
preprint isid/ms/2002/14 (2002), gives the inequality in equation (2) on
printed p. 1 and uses the equivalent scalar logarithmic-geometric mean
inequality in its differential argument on pp. 2–3.
