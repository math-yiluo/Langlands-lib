# Half-sums on the coroot of a wall

`VoganCartan.positiveRho S` is half the sum of the weights of a finite set $S$, defined using `finsum`. For a set of roots, `rootSum_basis` chooses one nonzero vector per root. Independence of weight spaces and their dimension one give a basis of the sum. Thus any endomorphism of this sum acting by the bracket with a Cartan element $H$ has trace $2\rho_S(H)$.

Suppose a wall of the chamber $S$ changes the sign of $\alpha$. Write $N=S\setminus\{\alpha\}$. By `wallCut`, both $\alpha$ and $-\alpha$ root vectors act by brackets on the sum for $N$. A coroot $H$ of $\alpha$ is their bracket for suitable choices of these vectors. The Jacobi identity identifies the action of $H$ with a commutator on that sum. Its trace vanishes, so $\rho_N(H)=0$.

Adding back $\alpha$ or $-\alpha$ contributes $1$ or $-1$ on $H$, by the normalization $\alpha(H)=2$. Thus `positiveRho_wall` gives the two evaluations in that order. `positiveRho_cross` gives the change $-\alpha$ on the entire Cartan. These internal computations provide the weight correction for changing the positive system by one root.
