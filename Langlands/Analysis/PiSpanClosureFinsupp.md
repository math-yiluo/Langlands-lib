# Closure of a span in a product of copies of a field

This module proves a duality criterion for the closure of a linear span in
the space $K^I$ of all functions $I\to K$, for a field $K$ with any topology
and the product topology on $K^I$. It is used to pass from a statement about
finitely many linear relations to a statement about a closure of a span.

## Statements

Let $S\subseteq K^I$ and $v\in K^I$. Write $\langle c,w\rangle=\sum_i c_i\,w_i$
for a finitely supported $c\in K^{(I)}$ (`I →₀ K`) and $w\in K^I$, in Lean
`c.sum (fun i s => s * w i)`. Assume that every $c$ with
$\langle c,\theta\rangle=0$ for all $\theta\in S$ also has $\langle c,v\rangle=0$.

- `exists_mem_span_eqOn_of_forall_finsupp`: for every finite set $J$ of
  indices there is $w$ in the span of $S$ with $w_j=v_j$ for all $j\in J$.
- `mem_closure_span_of_forall_finsupp`: $v$ lies in the closure of the span
  of $S$.

## Proofs

For the first statement, restrict functions to $J$ by the linear map
$\pi:K^I\to K^J$ (`LinearMap.funLeft`). If $\pi(v)$ were not in the image
under $\pi$ of the span of $S$, Mathlib's
`Submodule.exists_dual_map_eq_bot_of_notMem` (over a field every quotient
module is projective) gives a linear form $\ell$ on $K^J$ that vanishes on
that image and not at $\pi(v)$. By `LinearMap.pi_apply_eq_sum_univ`,
$\ell(\pi(w))=\sum_{j\in J}\ell(e_j)\,w_j$, so the coefficients
$c_j=\ell(e_j)$, extended by zero outside $J$ (`Finsupp.onFinset`), satisfy
$\langle c,w\rangle=\ell(\pi(w))$ for all $w$. Then $c$ annihilates $S$ but
not $v$, against the assumption.

For the second statement, a neighbourhood of $v$ in the product topology
contains, by `nhds_pi` and `Filter.mem_pi`, a box: functions whose values on
a finite set $J$ lie in neighbourhoods of the values of $v$. The function
$w$ of the first statement for this $J$ lies in the box and in the span,
which gives `mem_closure_iff_nhds`.
