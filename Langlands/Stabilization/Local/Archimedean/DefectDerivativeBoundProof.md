# Bounded derivatives on the real strongly regular set

In `Langlands.Stabilization.Local.Archimedean`, `defectDerivativeBound`
proves [`DefectDerivativeBoundStatement`](DefectDerivativeBound.md). For each
polynomial $D$ and each family member $f$, it bounds $\partial_D\varphi_f$
on $B_1\cap\mathrm{reg}$, where $B_r$ is the open Euclidean ball of radius
$r$ about zero. Write $B=\overline B_1$ for the closed unit ball and
$D_R(x)=\prod_{\alpha\in R}\|\alpha(x)\|$ for `rootDiscriminant R x`.

## From finitely many generators to one exponent

The composition law is needed only on the open set
$A=B_2\cap\mathrm{reg}$. Suppose $\varphi,\psi$ are smooth there and
$\psi=\partial_V\varphi$ on $A$. The lemma `derivative_product_on` gives
$$
  \partial_{UV}\varphi=\partial_U\psi\quad\text{on }A.
$$
It inducts on the polynomial $U$. For the unit polynomial, the monomial
with every exponent zero acts as the identity. Linearity of `evalOp` in
the polynomial then gives the constant and addition cases. For the step
from $U$ to $UX_i$, `fderiv_constantCoefficientOperator` in the direction
of the $i$-th coordinate vector identifies differentiation with multiplication
of the symbol by $X_i$. At each point of $A$ the induction hypothesis holds
on a neighborhood, so the Fréchet derivatives agree there.

In `chart_exponent`, apply (5) to each generator $U_i$, giving an exponent
$N_i$ valid for every family member. Set $N=\sup_i N_i$ using the finite
supremum in $\mathbb N$. For any $D$ choose the given expansion
$D=\sum_i U_i\,\mathrm{hc}(z_i)$. Write $z_i f$ for `act (zs i) f`.
By linearity, the local composition law and (6),
$$
  \partial_D\varphi_f(x)=\sum_i\partial_{U_i}\varphi_{z_i f}(x)
  \qquad (x\in A).
$$
This holds even at regular points on the boundary of $B$, since $B\subset B_2$.
On $B\cap\mathrm{reg}$, apply
[`IsBoundedWithExponent.mono`](DiscriminantBoundProof.md) with the same
root set to raise each $N_i$ to $N$. The extra factor $D_R^{N-N_i}$ is
bounded on $B$. Multiplying the triangle inequality by the nonnegative
$D_R(x)^N$ and summing the generator bounds gives
$$
  \|\partial_D\varphi_f(x)\|D_R(x)^N\le C_{D,f}.
$$
Only the exponent must be independent of both $D$ and $f$.

## Applying the hyperplane estimate

Fix $f$ and let $S=\{x:\ell_i(x)\ne 0\text{ for all }i\}$ for the real
forms in `RegularCut`. Its regularity hypothesis gives $B_2\cap S\subseteq A$.
The lemma [`singularDerivativeBound`](SingularDerivativeBoundProof.md)
requires smoothness on all of $S$. In `cut_off`, take a smooth bump $b$
centered at zero with inner radius $4/3$ and outer radius $5/3$. Then
$\psi=b\varphi_f$ is smooth on $B_2\cap S$ and locally zero outside $B_2$.
On $B_{4/3}\cap S$ the bump equals one. Applying `derivative_product_on`
with $V=1$ therefore gives $\partial_Q\psi=\partial_Q\varphi_f$ on
$B\cap S$ for every polynomial $Q$.

For $x\in B\cap S$, `RegularCut.compare` and nonvanishing give
$0<L(x)=\prod_i|\ell_i(x)|\le D_R(x)$. Hence
$$
  \|\partial_Q\psi(x)\|L(x)^N
  \le \|\partial_Q\varphi_f(x)\|D_R(x)^N
  \le c(Q),\qquad c(Q)=\max(C_{Q,f},0).
$$
Division by $L(x)^N$ gives exactly the hypothesis of `singularDerivativeBound`.
For the chosen $D$ its finite list $D_1,\ldots,D_p$ yields the bound
$\sum_{j=1}^p c(D_j)$ for $\|\partial_D\varphi_f\|$ on $B\cap S$.

## Returning to every regular point

The auxiliary hyperplanes can contain regular points. Each nonzero linear
form has a proper kernel with empty interior. Its complement is open by
continuity and dense, so `dense_cut` gives density of the finite intersection
$S$. Since $B_1$ is open, every $x\in B_1\cap\mathrm{reg}$ lies in the closure
of $B_1\cap S$. The original derivative is smooth on $A$ by
`contDiffOn_constantCoefficientOperator`. Its norm is continuous at $x$,
so `ContinuousWithinAt.closure_le` gives the same bound at $x$.

## Source and scope

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.1, printed pp. 1111–1112, and IX.8.2, (5)–(6) through the bound
immediately before (7), printed pp. 1114–1115 (PDF pp. 551–552 and 554–555,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The chart, the real cutting forms, the finite expansion, smoothness and
(5)–(6) are inputs. The later extension of the signed defect across walls
lies outside this bound.
