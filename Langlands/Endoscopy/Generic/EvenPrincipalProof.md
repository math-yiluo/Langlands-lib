# From the rational orthogonal chain to the simple root matrices

For $m=0$, `evenRegularRank` gives $X=0$, so the identity isometry works.
For $m=k+1$, `evenChain` gives a rational special orthogonal conjugate $Y$
whose last left hyperbolic vector maps to a nonisotropic middle vector
$w$. The adjoint action shows that $Y$ is skew for the rational Gram matrix.

Choose $r^2=d$ over a Galois extension $K$. By `sourceStatement` the
matrix $C=C_r$ is invertible and pulls the split polar matrix back to the
rational Gram matrix after extension of scalars. The relation
$ZC=CY_K$ then gives $Z_{ij}+Z_{j^*i^*}=0$ for $Z=CY_KC^{-1}$, where
the star interchanges the two halves of the hyperbolic basis.

The map $v\mapsto C v_K$ intertwines the chain actions and fixes the
standard outer vectors. If the middle coordinates of $w$ are $x,y$,
the transformed vector $W$ has coordinates $a=x+ry$ and $b=x-ry$.
Both are nonzero because $2ab=B(w,w)$ after extension of scalars.

The sum of the negative simple matrices with coefficients $1$ along the
chain and $a,b$ at the fork agrees with $Z$ on the left columns. On the
right columns the entries outside the right rows vanish for both matrices.
Skew symmetry gives the remaining entries except for the middle two by
two block. There the off-diagonal entries of $Z$ vanish by skew symmetry
in characteristic zero. Since $ZW$ has only a right coordinate, the
nonvanishing of $a,b$ forces the diagonal entries to vanish as well.
The simple sum also has zero middle block, completing the comparison.
