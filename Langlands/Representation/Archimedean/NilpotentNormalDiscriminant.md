# Integrability at the centre of a nilpotent slice

The estimate `integrableOn_normalEulerSlice` is a consequence of the normal Euler weights and the homogeneity of the adjoint discriminant. Let $x$ have nilpotent adjoint action in a nonzero finite-dimensional real Lie algebra $L$, and fix `NilpotentNormalEulerData` at $x$. In the resulting affine slice coordinates $p(v)=x+\sum_i v_i b_i$, local integrability of $D(p(v))^{-1/2}$ on a punctured closed ball of positive radius implies integrability on the whole closed ball for additive Haar measure. Here $D$ is `realAdjointDiscriminant`, and the reciprocal is assigned zero on the zero set.

For Cartan element $h$ and normal weights $w_i=1+j_i/2$, `normalEulerContraction` is the diagonal map $A$ with entries $\exp(-w_i)$. Its sup operator norm is at most $\exp(-1)$. The diagonal matrix gives $\det A=\exp(-\operatorname{tr} B)$, where $B$ is the normal Euler dilation. The eigenvector exponential formula for $x$ and the $b_i$ gives
$$
p(Av)=\exp(-1)\exp(\operatorname{ad}(h)/2)p(v).
$$
The second exponential is a Lie automorphism. Thus the reciprocal square root grows by the factor $\exp((\dim L-\operatorname{rank} L)/2)$. The trace of $B$ exceeds $\dim L/2$, so the Jacobian times this factor is strictly below one. The conclusion follows from `integrableOn_closedBall_of_linear_contraction`.
