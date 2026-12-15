# The lowest weight functional for a real discrete series

`SingleTranslation.Singleton.positiveSingletonHead` proves `RealPositiveSegmentHead 0 d δ`. Take an irreducible admissible block $\delta$ of size two with parameter the unitary discrete block induced from $d$. Use the parabolic, Levi projection, coefficient line and character of `RealPositiveSegmentHead`, in the case of segment length one. A module cohomologically induced as specified there with the indicated infinitesimal character is irreducible and receives a nonzero intertwiner from `descending 0 δ`.

Write $z=d.\mathrm{exponent}$ and $k=|d.\mathrm{weight}|+1$. Then $\bar z=-z$ and the weight is positive. In the standard module of this parameter, the vector `lowestVector` is compact-finite and takes value one at the identity. For the real rotation generator $J$, the formula `rightDerivative_lowestVector` gives eigenvalue $ki$. The scalar matrix $1$ acts by $2z$, and `isHoloEigen_lowestVector` gives eigenvalue $z+k/2$ for $e_{11}+i e_{12}$.

Use `realStandard_isUnitarizable_of_tempered` to pair the lowest vector in the first variable against an arbitrary vector in the second. The resulting linear functional is nonzero by definiteness. Skewness of real Lie directions and conjugate linearity in the first variable give its eigenvalues $2z$, $ki$ and $z-k/2$ on $1$, $J$ and $e_{11}-i e_{12}$ respectively. In paired coordinates these directions become

$$
1,\qquad i\operatorname{diag}(1,-1),\qquad
\begin{pmatrix}0&-i\\0&1\end{pmatrix}.
$$

They span the upper triangular algebra. The eigenvalues agree with the trace against the diagonal $(z+k/2,z-k/2)$, as required for the positive coefficient line.

The inverse of `exists_realTemperedBlockEquiv` and the surjection of `isSegmentQuotient_self_zero` transport the functional to the descending induction. Composing with a linear identification of the scalars with the coefficient line gives the Lie intertwiner. The two reductions `lieFunctionalReduction` and `functionalReduction` give compact equivariance and the head assertion.
