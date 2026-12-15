# Trace representatives and normalized coroots

This internal calculation relates the bracket definition of a Vogan coroot to the trace form $B$ of the ambient algebra. For a weight $\alpha$, `compactDual` represents its imaginary part on the real compact factor and `splitDual` represents its real part on the real split factor. The restrictions of $B$ are nondegenerate since both factors are stable under the dagger involution and $B(X,X^\dagger)>0$ for nonzero $X$.

For a root, write $D$ for `rootDual`, the split representative plus $i$ times the compact one. Orthogonality of the two factors and the reality properties of roots give $B(D,H)=\alpha(H)$ on each real factor, hence on the entire complex Cartan by linearity. Since $\alpha$ is nonzero, so is $D$. The complex dagger fixes $D$, so $\operatorname{Re}\alpha(D)>0$. The same reality properties show that $\operatorname{Im}\alpha(D)=0$.

For $Y,Z$ in the root spaces of $\alpha,-\alpha$, their bracket lies in the zero root space. Trace invariance gives $[Y,Z]=B(Y,Z)D$ by testing against real Cartan vectors and using nondegeneracy there. For nonzero $Y$ we may take $Z=Y^\dagger$ to get a nonzero pairing. Rescaling $Z$ then realizes $2D/\alpha(D)$ as a bracket. The normalization $\alpha(H_\alpha)=2$ forces this value for any coroot. Thus the coroot exists uniquely and is a positive real multiple of $D$.
