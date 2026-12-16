# Determinants of a frame and a period pairing

Fix a finite basis of a commutative algebra $T$ over $J$, a basis of a vector space $S$ over an extension $F$ with the same index set, and a $J$-linear map $\xi:T\to S^*$. `frameMatrix` is the matrix $E$ whose rows are the evaluations of the images of the first basis on the second basis. For an operator $S^*\to S$, `operatorMatrix` is the matrix $O$ of its pairing in the dual basis.

Suppose $\xi(sx)(\operatorname{op}(\xi(t)))=d\,\beta(s,ty)$ for a $J$-bilinear form with matrix $G$, viewing scalars in $F$. Expansion in the basis of $S$ and its dual gives $EOE^{\mathsf T}$ for the pairing before multiplication by $x$. Multiplication by $x$ introduces the transpose of its multiplication matrix on the left. The right side uses the multiplication matrix of $y$ on the right. Taking determinants yields `frameMatrix_det`,
$$
 N(x)\det(E)^2\det(O)=d^{|I|}\det(G)N(y).
$$

For $T=J\otimes_{\mathbf Q} M$, take $x=1\otimes ac$ and $y=z(1\otimes ca_0)$. With a basis extended from $M$ and the extended rational period form, the Gram matrix and the multiplication matrices of rational inputs are scalar extensions. The determinant commutes with this extension. `periodGram_det` cancels the nonzero norm of $c$ to obtain
$$
 N_{M/\mathbf Q}(a)\det(E)^2\det(O)
 = d^{|I|}\det(G_{\mathbf Q})N_{T/J}(z)N_{M/\mathbf Q}(a_0).
$$
