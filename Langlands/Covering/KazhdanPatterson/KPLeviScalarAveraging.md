# Intertwiners and scalar averaging

`KPScalarGeneration α` says that every element of the ambient group is a product of an element of the image of `α` and one centralizing that image. This is an algebraic condition motivated by the factorization of a covered Levi into a determinant-power subgroup and lifts of block scalars.

`KPScalarGeneration.exists_fixed_intertwiner` concerns two irreducible complex representations of groups admitting such factorizations over the same group $H$. Suppose there is a nonzero $H$-intertwiner $T$ between their restrictions. Choose subgroups $U$ and $S$ of the respective centralizers with finite orbits on vectors and nonzero fixed spaces. For any prescribed nonzero $U$-fixed vector $x$ there is an $H$-intertwiner $Q$ with $Qx\ne 0$, unchanged by precomposition with $U$, and with image in the $S$-fixed vectors.

The key observation is that $T$ is nonzero on some centralizer translate of $x$. Otherwise equivariance and the factorization put the full orbit of $x$ in the kernel, contradicting irreducibility. Write $P_U$ and $P_S$ for the linear finite-orbit means. They commute with the respective $H$-actions by functoriality of the mean. Since $P_S$ fixes a nonzero vector it is nonzero, so we can use the observation again in the target. This gives centralizer elements $a,b$ for which
$$Q=P_S\,\rho(b)\,T\,\tau(a)\,P_U$$
has nonzero value at $x$. Invariance of the means gives the two asserted properties. The argument only uses finite orbits and makes no topological assumption.
