# Proof of the filtration of a positively graded polynomial law

`RankOne.gradedLaw` proves [`GradedLawStatement`](GradedLaw.md). Fix a
`GradedLaw` $D$ on $F^n$ over an infinite field $F$: weights $w_j\ge 1$,
polynomials $p_j(x,y)$ with two-sided identity $0$, dilations
$D_z(x)_j=z^{w_j}x_j$ preserving $p$, and an operator $L$ commuting with
every $D_z$. The field is infinite so that a polynomial is determined by its
values; this is used in `lift` and in `weight_eq_of_entry` below, each time
through `Polynomial.funext`.

## The polynomial matrix

The entry $(i,j)$ of $A(t)$ evaluates to $(1+t)^{w_i}L_{ij}$. Pulling the
factor $(1+t)^{w_i}$ out of row $i$ of the product gives
$A(t)x=D_{1+t}(Lx)$. At $t=-1$ every entry contains $0^{w_i}=0$, because
$w_i>0$. Thus $A(-1)=0$ and $\det(1-A(-1))=\det 1=1\neq 0$.

## The filtration

The proof takes for $W_i$ the subspace `level D.w i` of vectors $v$ with
$v_j=0$ whenever $w_j\le i$, so $W_i$ is supported on the coordinates of
weight strictly greater than $i$. Every weight is positive, hence $W_0=F^n$.
With $m=\max_j w_j$ (`Finset.univ.sup D.w`, which is $0$ when $n=0$) every
coordinate is killed, so $W_m=0$. A larger index kills more coordinates,
so $W$ is antitone.

## Graded polynomials have no mixed terms of low weight

Let $\sigma$ be the set of the $2n$ variables of $p_j$, with weight
$\omega=(w,w)$ on both copies of $F^n$. Rewriting the hypothesis `graded`
(step `hgr`), $P=p_j$ satisfies $P(D_z u)=z^{d}P(u)$ with $d=w_j$, for all
$z\in F$ and $u\in F^\sigma$, where $D_z$ now scales the variable $k$ by
$z^{\omega_k}$. The lemma `no_mixed` states: if the nonzero coordinates of
$u$ have weight at least $a$, those of $v$ have weight at least $b$, and
$d<a+b$, then

$$
 P(u+v)-P(u)-P(v)+P(0)=0 .
$$

Its proof does not extract monomials of $P$; it works with the
one-variable polynomial ring $F[X]$ and reads off one coefficient.

1. `lift`: substituting $u_kX^{\omega_k}$ for the variable $k$ gives
   $P(u)X^d$ in $F[X]$. Evaluation at $z\in F$ commutes with the
   substitution (`eval_aeval`, by induction on $P$), so both sides take the
   values $P(D_zu)=z^dP(u)$, and they agree as polynomials since $F$ is
   infinite.
2. `mixed_mem`: in any commutative $F$-algebra $R$ with ideals $I,J$, if
   all $\alpha_k\in I$ and all $\beta_k\in J$, then
   $P(\alpha+\beta)-P(\alpha)-P(\beta)+P(0)\in IJ$. The proof is by
   `MvPolynomial.induction_on`. Constants and sums are immediate. For a
   product $P\cdot X_k$ the expression equals
   $$
   \bigl[P(\alpha+\beta)-P(\alpha)-P(\beta)+P(0)\bigr](\alpha_k+\beta_k)
   +\bigl(P(\alpha)-P(0)\bigr)\beta_k+\alpha_k\bigl(P(\beta)-P(0)\bigr),
   $$
   and $P(\alpha)-P(0)\in I$, $P(\beta)-P(0)\in J$ by the same induction
   (`aeval_sub_aeval_zero_mem`).
3. Take $R=F[X]$, $I=(X^a)$, $J=(X^b)$, $\alpha_k=u_kX^{\omega_k}$ and
   $\beta_k=v_kX^{\omega_k}$; these lie in $I$ and $J$ by the support
   conditions. By `lift`, applied to $u+v$, $u$, $v$ and $0$, the element of
   $IJ=(X^{a+b})$ from step 2 is
   $\bigl(P(u+v)-P(u)-P(v)+P(0)\bigr)X^d$. Its coefficient of $X^d$
   vanishes by `Polynomial.X_pow_dvd_iff`, because $d<a+b$.

This is the precise form of the monomial count on the page of the
statement: a term of $p_j$ involving both a variable of weight at least $a$
and one of weight at least $b$ has weight at least $a+b>w_j$.

## The congruence for the law

Let $s,r\in W_i$ and let $j$ have $w_j\le i+1$. Every coordinate of
$(x,y)$ has weight at least $1$, and a nonzero coordinate of $(s,r)$ has
weight at least $i+1$. Since $w_j<1+(i+1)$, `no_mixed` gives

$$
 p_j(x+s,y+r)-p_j(x,y)=p_j(s,r)-p_j(0,0).
$$

The vectors $(s,0)$ and $(0,r)$ are supported in weight at least $i+1$ and
$w_j<2(i+1)$, so `no_mixed` gives
$p_j(s,r)=p_j(s,0)+p_j(0,r)-p_j(0,0)$. The axis identities `right` and
`left` give $p_j(s,0)=s_j$, $p_j(0,r)=r_j$ and $p_j(0,0)=0$. Hence the
coordinate $j$ of $\operatorname{mul}(x+s,y+r)-\operatorname{mul}(x,y)-(s+r)$
vanishes for every $j$ with $w_j\le i+1$, that is, this vector lies in
$W_{i+1}$ (step `hmul`).

## Stability and the displacement

`weight_eq_of_entry`: if $L_{kl}\neq 0$ then $w_k=w_l$. Indeed, coordinate
$k$ of the commutation identity at the basis vector $e_l$ reads
$z^{w_l}L_{kl}=z^{w_k}L_{kl}$ for all $z\in F$. Cancelling $L_{kl}$,
$X^{w_l}$ and $X^{w_k}$ have the same values on $F$, so they are equal
polynomials and have the same degree. Hence each coordinate $(Ls)_j$ with
$w_j\le i$ is a sum of terms $L_{jl}s_l$ with $L_{jl}=0$ or $w_l=w_j\le i$,
and $L$ preserves every $W_i$. So do the dilations, hence $A(t)$, and
$B(t)=1-A(t)$ by $B(t)s=-A(t)s+s$.

Finally $Δ_t(x)=\operatorname{mul}(-A(t)x,x)$ by definition of
`displacement`, and
$Δ_t(x+s)=\operatorname{mul}\bigl(-A(t)x+(-A(t)s),\,x+s\bigr)$. For
$s\in W_i$ also $-A(t)s\in W_i$, and the congruence for the law with the
shifts $-A(t)s$ and $s$ gives
$Δ_t(x+s)-Δ_t(x)-B(t)s\in W_{i+1}$. This holds at every $t\in F$, whether
or not $B(t)$ is invertible.
