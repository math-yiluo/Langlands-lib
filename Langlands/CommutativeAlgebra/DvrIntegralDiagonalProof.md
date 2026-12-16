# An integral multiple of the generic separability tensor

`Langlands.CommutativeAlgebra.dvrIntegralDiagonal` proves
[`DvrIntegralDiagonalStatement`](DvrIntegralDiagonal.md). Let $R$ be a DVR
with fraction field $K$ and chosen uniformizer $t$. Let $A$ be a finite
flat commutative $R$-algebra and put $B=K\otimes_R A$. Write $\mu_R$ and
$\mu_K$ for multiplication on the tensor squares of $A$ and $B$ over their
respective base rings.

Since $A$ is finite over $R$, $B$ is finite over $K$ and hence of finite
type. Formal unramifiedness of $B$ over $K$ therefore gives, by
`Algebra.FormallyUnramified.iff_exists_tensorProduct`, a tensor
$p\in B\otimes_K B$ with
\[
  (1\otimes b-b\otimes 1)p=0\quad(b\in B),\qquad \mu_K(p)=1.
\]

Let $i(a)=1\otimes a$ in $B$. The proof composes `cancelBaseChange` with
`Algebra.TensorProduct.assoc` and takes the inverse to obtain
\[
  E\colon K\otimes_R(A\otimes_R A)\simeq B\otimes_K B.
\]
The map $f(w)=E(1\otimes w)$ sends $x\otimes y$ to $i(x)\otimes i(y)$.
Consequently $i\circ\mu_R=\mu_K\circ f$ on pure tensors, and additivity
extends this identity to every tensor. Flatness of $A$ and of $A\otimes_R A$
ensures that tensoring the injection $R\to K$ with either module preserves
injectivity. Thus both $i$ and $f$ are injective.

For any $R$-module $M$ and $z\in K\otimes_R M$, `IsLocalizedModule.surj`
gives $s\ne 0$ in $R$ and $m\in M$ with $s z=1\otimes m$. By
`IsDiscreteValuationRing.associated_pow_irreducible` there are $d\ge 0$
and a unit $u$ with $su=t^d$. Hence $1\otimes(um)=t^d z$. The helper
`clearUniformizerDenominator` proves this identity. Applying it to
$z=E^{-1}(p)$ gives $e\in A\otimes_R A$ with $f(e)=t^d p$.

For every $x\in A$ the image of $(1\otimes x-x\otimes 1)e$ under $f$
is $t^d(1\otimes i(x)-i(x)\otimes 1)p=0$. Injectivity of $f$ proves all
these equalities with the same $e$. Finally,
\[
  i(\mu_R(e))=\mu_K(f(e))=t^d\mu_K(p)=t^d\cdot 1_B=i(t^d\cdot 1_A).
\]
Injectivity of $i$ gives the required multiplication identity in $A$.
