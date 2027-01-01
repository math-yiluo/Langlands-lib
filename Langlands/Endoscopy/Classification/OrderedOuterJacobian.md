# The outer line parabolic in split dimension four

`OuterLine.UnipotentChangeStatement` is a coordinate version of the two changes of variables used in `SimultaneousTransfer.ParabolicChart` in `ParabolicIntegral`. It concerns a characteristic-zero nonarchimedean local field $F$. Fix any additive Haar measure $\mu$ on $F^2$ and use the residue-normalized absolute value on $F$.

Take the antidiagonal Gram matrix $J$ with entries one on the antidiagonal. For the isotropic first line, the Levi has blocks of sizes $1,2,1$. The element
\[
 \gamma=\operatorname{diag}\left(a,
 \begin{pmatrix}0&u\\u^{-1}&0\end{pmatrix},a^{-1}\right)
\]
is in the determinant $-1$ component, with $a,u$ nonzero and $a^2\ne 1$. The upper radical consists of the upper block unitriangular isometries. The statement identifies these with the additive plane via
\[
 N(x)=\begin{pmatrix}
 1&-x_1&-x_0&-x_0 x_1\\0&1&0&x_0\\0&0&1&x_1\\0&0&0&1
 \end{pmatrix}.
\]
It asserts injectivity, the addition law, preservation of $J$ and the converse for every such upper block matrix. In these coordinates conjugation by $\gamma$ acts by $A=a\left(\begin{smallmatrix}0&u\\u^{-1}&0\end{smallmatrix}\right)$. On the opposite radical with coordinates $N(x)^t$ it acts by $A'=(A^{-1})^t$. The right coordinate in $N(-x)\gamma N(x)=\gamma N(Bx)$ is $B=1-A^{-1}$.

Write $r=|a|$ and $j=|1-a^{-2}|$. The two positive factors give the pushforwards $A_*\mu=(r^2)^{-1}\mu$ and $B_*\mu=j^{-1}\mu$. The product of the half modulus and absolute Jacobian satisfies
\[
 (rj)^2=|\det(1-A)\det(1-A')|.
\]
The right side is the moving determinant in the two off-Levi directions. The same $\mu$ works for all $u$, so the calculation does not choose a scale separately for different rational representatives.

These formulas come from multiplying the displayed matrices and applying `BaseChange.map_linearEquiv_residueAbsolute` to the two invertible coordinate maps. This specializes the unipotent measure comparison in the convention of `ParabolicChart.commutator`. No claim about a choice of centralizer quotient measure is part of this statement.
