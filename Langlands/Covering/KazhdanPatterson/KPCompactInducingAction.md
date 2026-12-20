# The inducing action at imaginary block parameters

For a block shape $B$ write $Q$ for the corresponding parabolic over the infinite adeles. Given a representation $\rho$ of $Q$ by bounded linear operators, `kpInfiniteInducingAction` multiplies $\rho(q)$ by the scalar of `kpInfiniteInducingScalar`. This scalar is the product of the phase factors $\exp(i a_j \log |\det q_j|)$ on the diagonal blocks and the positive square root of the pairwise determinant character `kpInfiniteBlockModulus`.

The linearity of the logarithmic height under multiplication, multiplicativity of the square root on nonnegative reals and continuity of the block determinants give the continuous character `kpInfiniteInducingCharacter`. All phases have norm one. Thus if $\rho$ acts by isometries, the squared norm of a vector after applying the inducing action is its original squared norm times the pairwise determinant character. Joint continuity follows from that of $\rho$.

On the kernel of the block heights the scalar equals one because the phases and the pairwise determinant character are trivial there. The compact intersection of $Q$ with the standard infinite compact subgroup lies in this kernel by `kpInfiniteBlockHeight_compact`. Hence all parameters restrict to the same action `kpBlockCompactAction`, the restriction of $\rho$.
