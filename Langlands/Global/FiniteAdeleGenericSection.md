# Generic sections from independent scalar directions

Let $A$ denote the ring of finite adeles of $\mathbb Q$. Consider a bilinear
map $L:E\times D\to Y$, where $Y=A^I$ for a finite set $I$. Suppose there are
$u,w\in E$ and linear maps $p,q:Y\to D$ such that
$$
L(u,p(y))=L(w,q(y))=y,\qquad L(w,p(y))=L(u,q(y))=0.
$$
Then `ae_exists_section` gives an $A$-linear right inverse of $L(x,-)$ for
almost every $x$. Here $E$ has the module topology with continuous addition
and scalar action, second countable topology, Borel measurable structure and
an s-finite additively left-invariant measure.

The proof uses `ae_isCoprime_det` for the two endomorphism families
$F(x)=L(x,p(-))$ and $G(x)=L(x,q(-))$. This determinant lemma works on any
finite free target. A choice of basis shows the determinants are continuous
by continuity of linear maps from the module topology and of the matrix
determinant. Shifting $x$ by $su+tw$ adds $s$ and $t$ times the identity to
the respective endomorphisms. Their determinants are thus the characteristic
polynomials of $-F(x)$ and $-G(x)$ evaluated at $s$ and $t$, respectively.
`ae_isCoprime_of_shifts` applies since both polynomials are monic.

For coprime determinants, choose $a,b$ with $a\det F+b\det G=1$.
`exists_section_of_det_isCoprime` constructs the section
$a p\operatorname{adj}(F)+b q\operatorname{adj}(G)$ using the matrix
adjugate in the coordinate basis. The verification is `Matrix.mul_adjugate`
transported to linear maps and holds over any commutative ring.
