# Coordinates on the incidence equations

`CartanIncidenceCoordinatesStatement` packages the polynomial incidence lift and its Jacobian in `PolynomialMatrixChart`. Fix a root frame, separating grading, gallery and real Lie algebra basis. There are fixed real-linear matrix entries $\varphi_{ij}$ on the ambient algebra, a selection $s$ of toral rows, a linear map $b$ for flag coordinates, a permutation of rows and a nonzero constant $c$. For each column $j$ and each unit $u$, some row $i$ satisfies
$$1\le n |\varphi_{ji}(u^{-1})|\,|\varphi_{ij}(u)|,$$
where $n$ is the complex dimension of the complexified ambient algebra.

Fix any row choice $i=\rho(j)$, gallery branches and flag representative $k$. A single polynomial chart applies to all local triangular families $K=kN,T$ satisfying the incidence hypotheses over translated product coordinates and having nonzero $\Delta=\det(1-T^{-1}P)$ at zero, with $P$ the negative projection. For a gallery run $D$ at zero on these branches the coordinate values are the negated negative coefficients of $b(N)$, the gallery parameters and the selected entries $\delta_{s(t)}$ from the diagonal of $T$ and the chosen matrix entries of the base group element. All these values are taken at the origin and ordered by the fixed permutation. The chart realizes the group matrix family with these values and complex Jacobian determinant $J$ satisfying
$$J\det(K)\Delta=c\left(\prod_i D.\mathrm{diag}_i\right)\prod_t\delta_{s(t)}.$$
This is an internal coordinate formula for estimating the lifted Jacobian.
