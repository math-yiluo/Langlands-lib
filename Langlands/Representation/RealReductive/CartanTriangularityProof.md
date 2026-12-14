# The lowest weight of a transformed root vector

`Langlands.RealReductive.cartanTriangularity` proves `CartanTriangularityStatement` in a Cartan root frame $B$. Write $w_i=f(\alpha_i)$ for the real weight of the basis vector with label $\alpha_i$.

Let $x$ have root label $\alpha$ and let $i$ be a nonzero coordinate of $Tx$ of least real weight. For $Y$ in the Cartan put $y=1\otimes Y$. Since $Ty-y$ has strictly positive weights, the bracket $[Ty-y,Tx]$ has weights strictly above $w_i$. Its $i$-th coordinate vanishes. But $[Ty,Tx]=T[y,x]=\alpha(Y)Tx$, and taking the $i$-th coordinate of $[y,Tx]$ multiplies that coordinate of $Tx$ by $\alpha_i(Y)$. Hence $\alpha_i=\alpha$.

Applied to each basis vector this proves triangularity. It also shows that the component at the original weight of a transformed root vector still has the same root label. In particular the graded map preserves each root space even when $f$ identifies several labels. For an upper map, fixing the complex Cartan modulo positive weights is equivalent to fixing it pointwise on the associated graded, by projection onto real weight zero.

Finally let $D$ be the adjoint of a Cartan element. It acts by a scalar on each root space and fixes the zero root space. When $f$ separates the labels, the graded part of any upper $p$ preserves the labels and so commutes with $D$. Multiplicativity of the associated graded and the formula for the graded inverse give $\operatorname{gr}(p D p^{-1})=D$. This also verifies the test on the complex Cartan.
