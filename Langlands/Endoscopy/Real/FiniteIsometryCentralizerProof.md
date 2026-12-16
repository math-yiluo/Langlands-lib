# The Cayley argument for a finite isometry centralizer

`Langlands.Endoscopy.Real.finiteIsometryCentralizer` proves
[`FiniteIsometryCentralizerStatement`](FiniteIsometryCentralizerStatement.md).
Write $C$ for the centralizer of $S$ in the isometry group of $B$. The proof
uses finiteness of $C$ itself. It works in every finite dimension, including
zero, for either sign $\varepsilon$ and allows a degenerate form.

## A family of isometries

Suppose $X$ commutes with $S$ and satisfies $B(Xx,y)+B(x,Xy)=0$ for all
$x,y$. For $t$ outside the spectra of both $X$ and $-X$, `exists_cayley`
uses `spectrum.notMem_iff` and `Module.End.isUnit_iff` to obtain linear
equivalences $m=tI-X$ and $p=tI+X$. Set $c_t=p\circ m^{-1}$, so that
$c_t(mx)=px$.

The field involution is trivial, so $B(Xx,ty)=-B(tx,Xy)$. Expanding in
both variables now gives
$$
 B(px,py)=t^2 B(x,y)+B(Xx,Xy)=B(mx,my).
$$
Since $m$ is onto, this proves that $c_t$ preserves $B$. For $s\in S$,
linearity and commutation with $X$ give $s(px)=p(sx)$ and $s(mx)=m(sx)$.
Thus $s c_t(mx)=p(sx)=c_t s(mx)$, proving $c_t\in C$ by surjectivity again.

## Two parameters give the same isometry

In `skew_eq_zero`, `Module.End.finite_spectrum` makes the excluded union
finite. The field has characteristic zero and is infinite. On the infinite
complement, `Finite.exists_ne_map_eq_of_infinite` gives distinct $t,u$
with $c_t=c_u=c$ because $C$ is finite. Subtracting
$$
 c(tx-Xx)=tx+Xx,\qquad c(ux-Xx)=ux+Xx
$$
gives $(t-u)c(x)=(t-u)x$. Cancelling $t-u$ shows that $c$ fixes every
vector. The first equation then gives $-Xx=Xx$, so $2Xx=0$. Cancelling
$2$ proves $X=0$.

## Inversion fixes the centralizer

For any isometry $f$, apply form preservation to $x,f^{-1}y$ to get
$B(fx,y)=B(x,f^{-1}y)$. Applying this formula to $g\in C$ and its inverse
shows that $g-g^{-1}$ is skew-adjoint. Both terms commute with $S$, so the
vanishing result gives $g=g^{-1}$ and hence $g^2=1$. Applying the same
identity to a product gives $gh=(gh)^{-1}=h^{-1}g^{-1}=hg$.

In AGIKMS, arXiv:2410.13504v3, Appendix E.1, pp. 196–197, the argument
for extending a character uses the component group of the orthogonal
centralizer. The Cayley argument here establishes commutativity and the
square identity directly when the centralizer is finite. Finiteness of a
component group alone would only force two transforms to lie in the same
component.
