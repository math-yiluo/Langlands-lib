# The superdiagonal filtration and the truncated exponential

Let $\mathfrak n_k$ = `nfilt R n k` be the matrices supported on the superdiagonals of index at
least $k$ (see `UnitriangularEquations`), so $\mathfrak n_a\mathfrak n_b\subseteq
\mathfrak n_{a+b}$. The main result, `ulog_uexp_mul_perturb_mem_nfilt`, says that for
$k\ge1$, $a,b\in\mathfrak n_1$ and $w_a,w_b\in\mathfrak n_k$,

$$
\log(\exp(a+w_a)\exp(b+w_b))-\log(\exp a\exp b)-(w_a+w_b)\in\mathfrak n_{k+1},
$$

with `uexp F n` and `ulog F n` the truncated series of `NilpotentExpLog`. Equivalently, in the
coordinates $x\mapsto\exp x$ the group law is the identity plus higher-order terms along the
filtration.

## Proof

* `pow_add_sub_pow_mem_nfilt`, `pow_add_sub_pow_mem_nfilt_succ`: for $Y\in\mathfrak n_1$ and
  $w\in\mathfrak n_k$, $(Y+w)^m-Y^m\in\mathfrak n_k$ for all $m$, and
  $\in\mathfrak n_{k+1}$ for $m\ge2$, since every term of the expansion containing $w$ and
  at least one other factor from $\mathfrak n_1$ lies in $\mathfrak n_{k+1}$. Induction on
  $m$.
* `series_perturb_mem_nfilt`: hence for a truncated power series
  $s(Y)=\sum_{i<N}c_iY^i$, $s(Y+w)-s(Y)-c_1w\in\mathfrak n_{k+1}$ (the term $c_1w$ only when
  $N>1$): the terms of degree $0$ and $1$ give exactly $c_1w$, the others lie in
  $\mathfrak n_{k+1}$.
* Both series have $c_1=1$. This gives `uexp_perturb_mem_nfilt`,
  $\exp(Y+w)-\exp Y-w\in\mathfrak n_{k+1}$, and `ulog_perturb_mem_nfilt`,
  $\log(g+w)-\log g-w\in\mathfrak n_{k+1}$ for $g-1\in\mathfrak n_1$ (the logarithm is a series
  in $g-1$). If $n\le1$, then $w\in\mathfrak n_k$ is already zero.
* For the product write $\exp(a+w_a)=\exp a+\delta_a$ and $\exp(b+w_b)=\exp b+\delta_b$, with
  $\delta_a-w_a,\delta_b-w_b\in\mathfrak n_{k+1}$. Then
  $\exp(a+w_a)\exp(b+w_b)=\exp a\exp b+w'$ with
  $w'=\delta_a\exp b+\exp a\,\delta_b+\delta_a\delta_b$, and since $\exp a-1$ and $\exp b-1$ lie in
  $\mathfrak n_1$ (`uexp_sub_one_mem_nfilt`), $w'-(w_a+w_b)\in\mathfrak n_{k+1}$ and
  $w'\in\mathfrak n_k$. The perturbation of the logarithm at the unitriangular matrix
  $\exp a\exp b$ by $w'$ gives the result.
