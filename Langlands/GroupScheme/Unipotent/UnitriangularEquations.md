# Unitriangular matrix groups cut out by polynomial equations

This module is a matrix model for a unipotent group over a field $F$: polynomial equations
in the entries of $n\times n$ matrices whose solutions in every commutative $F$-algebra are
unitriangular matrices closed under products.

## Definitions

* `nfilt R n k`: the matrices $Y$ over $R$ with $Y_{ij}=0$ whenever $j<i+k$. So
  `nfilt R n 1` is the space of strictly upper triangular matrices, and products add the
  indices (`mul_mem_nfilt`), so `nfilt R n n` is zero (`eq_zero_of_mem_nfilt`) and every
  element of `nfilt R n 1` satisfies $Y^n=0$ (`pow_eq_zero_of_mem_nfilt`).
* `matEval F n g f`: evaluation of a polynomial $f\in F[x_{ij}]$ at a matrix $g$.
* `UnitriangularEquations F n`: an ideal $I\subseteq F[x_{ij}]$ containing $x_{ii}-1$ and
  $x_{ij}$ for $j<i$, vanishing at the identity matrix, and such that over every commutative
  $F$-algebra the product of two solutions is a solution.
* `points R`: the solutions over $R$. They satisfy $g-1\in$ `nfilt R n 1`
  (`sub_one_mem_nfilt`), contain $1$ and are closed under products and powers.
* `lie`: the tangent space at $1$, the matrices $Y\in M_n(F)$ with
  $\sum_{p}\partial_p f(1)\,Y_p=0$ for all $f\in I$. By the first-order Taylor expansion over
  the dual numbers (`snd_mvAeval_dual`), $Y\in\mathfrak u$ exactly when $1+\varepsilon Y$
  is a solution over $F[\varepsilon]$ (`mem_lie_iff`). Every tangent vector is strictly upper
  triangular (`lie_mem_nfilt`), because the equations $x_{ii}-1$ and $x_{ij}$ ($j<i$) have
  constant differentials.

## Exponential and logarithm

Let $F$ have characteristic zero.

`uexp_mem_points`: for $Y\in\mathfrak u$, $\exp Y=$ `uexp F n Y` is a solution over $F$.
The polynomial path `expPath Y`, $t\mapsto\exp(tY)$ with entries in $F[t]$, satisfies
$\frac{d}{dt}\exp(tY)=\exp(tY)Y$ (`derivative_expPath`). The derivation
$D_Y$ = `invDeriv Y` of $F[x_{ij}]$ along the left-invariant vector field $x\mapsto xY$
preserves $I$ (`invDeriv_mem`): evaluating at the generic solution in $F[x_{ij}]/I$, the
dual-number matrix $x+\varepsilon xY$ is a solution (`dualMat_mul_mem_points`, from closure
under products applied to $x$ and $1+\varepsilon Y$), and its $\varepsilon$-coefficient
is $D_Y f$. By the chain rule, for $f\in I$ the $k$-th derivative of $f(\exp(tY))$ is
$(D_Y^kf)(\exp(tY))$, which vanishes at $t=0$ because $D_Y^kf\in I$ and $1$ is a solution.
In characteristic zero all coefficients of $f(\exp(tY))$ therefore vanish
(`matEval_expPath_eq_zero`), and $t=1$ gives the claim.

`ulog_mem_lie`: for a solution $g$ over $F$, $L=\log g=$ `ulog F n g` lies in
$\mathfrak u$. Here $\exp L=g$, and $\exp(kL)=g^k$ for all $k\in\mathbb N$ by
`uexp_add_of_commute`, so for $f\in I$ the polynomial $f(\exp(tL))$ vanishes at every natural
number $t=k$; it has infinitely many roots and is zero. Differentiating at $t=0$, where
$\frac{d}{dt}\exp(tL)|_{t=0}=L$ (`eval_derivative_expPath_zero`), gives the linear
equation defining $\mathfrak u$.
