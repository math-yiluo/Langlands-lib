# Propagation up to the crossing of a root

`Langlands.RealReductive.cartanGalleryJacobian` proves `CartanGalleryJacobianStatement`. Fix the input direction $E_j$. For $i\le j$ this vector remains positive in chamber $i$. Thus whenever $V_{ij}=T_i\operatorname{ad} E_j$, the variation formula in the run gives $J_{ij}=z_i[E_j]_i$. For $i<j$ this is zero because the ordered basis indices are distinct.

Induct on $i$ up to and including $j$. The initial variation has the required form. At $i<j$ the zero entry just computed permits propagation by left multiplication alone. Since $T_{i+1}=M_i T_i$, the same form holds at $i+1$. This proves all entries above the diagonal vanish, and the formula at $i=j$ gives the diagonal. The lower triangular determinant formula gives the product. Each factor is nonzero, and taking norms and using the product identity in the run gives the final equality.
