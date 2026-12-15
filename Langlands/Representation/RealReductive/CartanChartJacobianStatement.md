# The coordinate determinant in a real Lie algebra basis

`CartanChartJacobianStatement` fixes a Cartan root frame, a separating functional, a gallery, weights separating the complex center, and a real basis $a$ of the Lie algebra. It gives an ordering of the coordinates, a fixed selection of toral rows, a complex-linear flag readout $b$, and a nonzero complex constant $c$. For any family of real-linear matrix functionals $\varphi_j$ there is a real-linear map $Q$ with complex coordinates. It reads, in the specified order,

* the negative root coordinates of $-b(N)$,
* the supplied positive parameter vector,
* the chosen entries of the family $\delta$ of diagonal coefficients of $T$ and matrix coefficients $\varphi_j(x)$.

Suppose the complexified left variations of $\varphi_j$ on the center are $\varphi_j(x)\mu_j$, $N$ is lower unipotent for the grading, and $T$ is upper triangular. Take any complex linear isomorphism $e=K(1-HP)$ with $K$ fixing the center and $P$ the negative root projection. For each basis vector put
$$
z_j=e^{-1}(1\otimes a_j),\qquad D_j=-N\operatorname{ad}(Pz_j),\qquad U_j=T\operatorname{ad}(z_j-Pz_j).
$$
For any complex-linear parameter differential $J$, write $M$ for the matrix of $J(T\operatorname{ad}(-))$ on the ordered positive root vectors. Then the matrix with columns $Q(xa_j,D_j,U_j,J(U_j))$ has determinant satisfying
$$
\det\big[Q(xa_j,D_j,U_j,J(U_j))\big]_j\,\det e
= c\det M\prod_t \delta_{s(t)},
$$
where $s$ selects the toral rows. This is the adapted Cartan determinant formula transported to the complexification of a fixed real basis. The form of $e$ accommodates the flag differential with $H=T^{-1}$.
