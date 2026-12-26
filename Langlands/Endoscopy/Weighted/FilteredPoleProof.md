# Proof of the pole order on one filtered radical

`Langlands.Endoscopy.Weighted.Unramified.RankOne.filteredPole` proves
[`FilteredPoleStatement`](FilteredPole.md). The module first proves
`filteredPole_of_filteredInverse`, which derives the statement from
[`FilteredInverseStatement`](FilteredInverse.md), and then applies it to
`Unramified.filteredInverse` of [FilteredInverseProof](FilteredInverseProof.md).
The route is the one sketched on the statement page: clear the reciprocal
determinant from the inverse formula, remove the common power of $t$, and
compare two formulas on the invertible locus.

## Notation

Fix the infinite field $F$, the integers $n,d$, the polynomial map $p$ and
the polynomial matrix $A(t)$. Write $D=\det(1-A)\in F[t]$, so that
$D(t)=\det(1-A(t))$ by `FilteredPole.eval_det` (the determinant commutes with
the evaluation ring homomorphism). Write $\Delta_t$ for `displacement p A t`.
Polynomials in $t$ with coefficients polynomial in $z=(z_1,\dots,z_n)$ are
elements of `Polynomial (MvPolynomial (Fin n) F)`; such an $R$ is evaluated
at $(t,w)$ as `R.eval₂ (MvPolynomial.eval w) t`, written $R(t,w)$.

From `FilteredInverseStatement` with $F,n,d,p$ one obtains one polynomial
vector $q$ in the variables `FilteredInverse.Var n` (matrix entries, one
reciprocal determinant, target coordinates). For $t$ with $D(t)\neq0$ put
$y_t(w)=q(A(t),D(t)^{-1},w)$, the evaluation of $q$ at `invPoint A t w`. The
filtration hypothesis of `FilteredPoleStatement` at such a $t$ is exactly the
hypothesis of `FilteredInverseStatement` for the matrix $A(t)$, so $y_t$ is a
two-sided inverse of $\Delta_t$. Since $D(t_0)\neq0$ for some $t_0$,
$D\neq0$; over the infinite field $F$ the set $\{t : D(t)\ne 0\}$ is the
complement of the finite root set of $D$, so it is infinite.
`FilteredPole.eq_of_eval_eq_of_ne_zero` records the consequence used
throughout: two elements of $F[t]$ that agree at every $t$ with $D(t)\neq0$
are equal (`Polynomial.eq_of_infinite_eval_eq`).

## Clearing the determinant

`FilteredPole.exists_numerator` shows that for every polynomial $G$ in the
variables `FilteredInverse.Var n` there are $N\in\mathbb N$ and a polynomial $R$ in $t$
with coefficients in $F[z]$ such that
$$
  R(t,w)=D(t)^N\,G(A(t),D(t)^{-1},w)\qquad\text{whenever } D(t)\neq0 .
$$
The proof is induction on $G$ (`MvPolynomial.induction_on`). A constant $a$
takes $N=0$ and $R=a$. A sum takes $N_1+N_2$ and
$R_1D^{N_2}+R_2D^{N_1}$, with $D$ embedded by constant coefficients. Multiplying by a variable:
a matrix entry $X_{ab}$ multiplies $R$ by $A_{ab}(t)$; the reciprocal
determinant raises $N$ by one and keeps $R$, since
$D(t)^{N+1}\,G\,D(t)^{-1}=D(t)^NG$ when $D(t)\neq0$; a target coordinate
$T_j$ multiplies $R$ by the constant polynomial $z_j$.

Apply this to $G_j=$ `bind₁ q (f j)`, whose value at `invPoint A t w` is
$f_j(y_t(w))$ (`MvPolynomial.eval₂Hom_bind₁`). Since $\kappa$ is finite, take
$M=\max_j N_j$ and replace $R_j$ by $R'_j=R_jD^{M-N_j}$. Then
$R'_j(t,w)=D(t)^Mf_j(y_t(w))$ when $D(t)\neq0$.

## Substituting the displacement

For a fixed vector $x$, `FilteredPole.dispPoly p A x` is the vector of
polynomials in $t$ obtained by evaluating $p$ at $(-A(t)x,x)$ with $A$ kept
polynomial; `eval_dispPoly` shows that its value at $t$ is $\Delta_t(x)$.
`FilteredPole.subst p A x R` substitutes it for $z$ in $R$, giving an
element of $F[t]$ whose value at $t$ is $R(t,\Delta_t(x))$ (`eval_subst`).
It is multiplicative and fixes the powers of $t$ (`subst_mul`,
`subst_X_pow`).

For $D(t)\ne0$ the left inverse property gives
$R'_j(t,\Delta_t(x))=D(t)^Mf_j(y_t(\Delta_t(x)))=D(t)^Mf_j(x)$. By the
polynomial identity in $t$ with $x$ fixed,
$$
  \operatorname{subst}_x(R'_j)=D^M\,f_j(x)\qquad\text{in } F[t]
$$
for all $j$ and $x$.

## The common power of $t$

Write $D=t^m u_0$ with $u_0(0)\neq0$
(`Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd` at $0$, with
`Polynomial.X_dvd_iff`), so $D^M=t^{mM}u_0^M$.

At $x=0$ the displacement $\Delta_t(0)=p(0,0)$ does not depend on $t$, so
`subst_zero` identifies $\operatorname{subst}_0(R)$ with the coefficientwise
evaluation of $R$ at the fixed point $c=\Delta_0(0)$. For an index $j_0$
with $f_{j_0}(0)\ne0$, the coefficient of $t^{mM}$ in
$\operatorname{subst}_0(R'_{j_0})=t^{mM}u_0^Mf_{j_0}(0)$ is
$u_0(0)^Mf_{j_0}(0)\neq0$; it is also the evaluation at $c$ of the
coefficient of $t^{mM}$ in $R'_{j_0}$, which is therefore nonzero.

Let $e$ be the least $i$ such that some $R'_j$ has a nonzero coefficient of
$t^i$ (`sInf` of a set of natural numbers, nonempty by the previous
paragraph). Then $e\le mM$, some $R'_{j_1}$ has a nonzero coefficient of
$t^e$, and every $R'_j$ is divisible by $t^e$ (`Polynomial.X_pow_dvd_iff`):
$R'_j=t^eS_j$, and the constant coefficient of $S_{j_1}$ is nonzero. Put
$k=mM-e$ and $u=u_0^M$, so $u(0)\neq0$. In $F[t]$,
$$
  t^e\operatorname{subst}_x(S_j)=t^e\,t^k\,u\,f_j(x),
$$
and cancelling $t^e$ in the domain $F[t]$ and evaluating at $t$ gives
$S_j(t,\Delta_t(x))=t^ku(t)f_j(x)$ for all $t$, $x$ and $j$. With the
nonzero constant coefficient of $S_{j_1}$ this is `Pole` for $k$ with the
numerators $S$ and the unit $u$ (`Order S k k` asks only for a nonzero
coefficient of $t^0$).

## Uniqueness

Suppose `Pole` holds for $k_1$ with $(u_1,P_1)$ and for $k_2$ with
$(u_2,P_2)$, and choose $j$ with the constant coefficient of $P_{2,j}$ a
nonzero polynomial in $z$. Over the infinite field there is $z$ at which it
does not vanish (`MvPolynomial.funext`). Fix this $z$. For $D(t)\neq0$ the
right inverse property gives $\Delta_t(y_t(z))=z$, so the two pole formulas
at $x=y_t(z)$ give
$$
  t^{k_2}u_2(t)\,P_{1,j}(t,z)=t^{k_1+k_2}u_1(t)u_2(t)f_j(y_t(z))
  =t^{k_1}u_1(t)\,P_{2,j}(t,z).
$$
By the polynomial identity in $t$ with $z$ fixed,
$t^{k_2}u_2a_1=t^{k_1}u_1a_2$ in $F[t]$, where $a_i$ is $P_{i,j}$ with its
coefficients evaluated at $z$. If $k_1<k_2$, then $t^{k_1+1}$ divides the
right side, so $t$ divides $u_1a_2$ and its constant coefficient
$u_1(0)a_2(0)$ vanishes; but $u_1(0)\ne0$ and $a_2(0)$ is the nonzero value
at $z$ of the constant coefficient of $P_{2,j}$. Hence $k_2\le k_1$, and by
symmetry $k_1=k_2$.
