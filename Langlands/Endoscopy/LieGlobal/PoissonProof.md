# Poisson summation for adelic conjugates

`adjointPoisson` proves [the pointwise Lie algebra formula](Poisson.md).
It supplies the Poisson step used after (3) in Waldspurger, *Le lemme
fondamental implique le transfert*, §10.11, p. 230.

Fix an adelic point $g$ and write $M$ for `adjointRowMatrix c g`.
`lieRow_adjoint` uses naturality of the Lie coordinates for the diagonal
map to the adeles, followed by the action formula for the adjoint
representation. Transposition converts its column action to the row
action $v\mapsto v M$.

Write $B$ also for the diagonal image of the rational Gram matrix.
From $M B M^t=B$ we deduce
\[
  |\det M|_{\mathbb A}^2=1,\qquad M B=B M^{-t}.
\]
Indeed, the absolute determinant is multiplicative and unchanged by
transpose, and the product formula gives $|\det B|_{\mathbb A}=1$.
Positivity then gives $|\det M|_{\mathbb A}=1$. Right multiplication
of the matrix identity by $M^{-t}$ gives the second equality.

Let $\varphi$ be the test in row coordinates. Its Schwartz–Bruhat
bound remains a row domination bound after right multiplication by $M$.
The [periodization summability theorem](../../Global/RankinSelberg/EqualAnalyticPoisson.md)
at zero proves absolute convergence on the original side.
Apply [row Poisson summation](../../Global/RankinSelberg/EqualAnalyticPoissonGL.md)
to $\varphi$ and $M$. The determinant factor disappears. Reindex the
original side by rational Lie coordinates and the dual side by those
coordinates followed by $v\mapsto vB$, a bijection with inverse given by
$B^{-1}$. This latter change commutes with diagonal embedding, so the
new Fourier argument is
\[
  (vB) M^{-t} = (vM) B.
\]
This is exactly the argument in `lieFourier` at the conjugated Lie vector.
The reindexed `HasSum` proves convergence on the dual side to the
original sum. Integrability over the group quotient is a separate issue.
