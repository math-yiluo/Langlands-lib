# Proof of the root scale and Cartan formulas of a twisted diagram

`Langlands.Endoscopy.Weighted.diagramRootScale` proves
[`DiagramRootScaleStatement`](DiagramRootScale.md). The notation follows
that page: $s$ is `diagramTwist θ`, $\pi$, $f$, $e_1$, $e_2$ are the maps of
`DiagramTorusMaps`, and for a row $i$ of a `DiagramRootTable` the factors
`firstCorootFactor`, `secondRootFactor`, `normFactor` are $u_i,v_i,m_i$,
the ambient root is $\alpha_i$, the length is $d_i$ and the multiplier is
$k_i=m_i d_i$ (`DiagramRootTable.multiplier`). Write $a_i$, $b_i$ for the
roots of $A$ at $i$ and of $B$ at the matched index.

## Two lattice facts

`DiagramTorusMaps.π_twist` shows $\pi(sx)=\pi(x)$. Indeed $x-sx$ satisfies
the kernel condition of `DiagramTorusQuotient` with $m=1$ and $y=x$, so
$\pi(x-sx)=0$. Writing $s^\ell$ as the $\ell$-fold iterate of $s$
(`LinearEquiv.pow_apply`), induction on $\ell$ gives
$\pi(s^\ell x)=\pi(x)$ (`π_twist_pow`). Summing over
$0\le\ell<d$ gives `π_diagramNorm`:

$$
  \pi(N_d x)=d\,\pi(x).
$$

Since $s$ fixes every $f(y)$, it fixes it under every iterate
(`twist_pow_f`, from `Function.iterate_fixed`). Hence the $d$ terms of the
root sum at $f(y)$ coincide, and `diagramRootSum_f` gives

$$
  \sum_{\ell<d}\alpha\bigl(s^\ell f(y)\bigr)=d\,\alpha(f(y)).
$$

## Positivity and coprimality

`DiagramRootCase.normFactor_pos` checks $m>0$ in each of the four rows, so
$k_i=m_i d_i>0$ because $d_i>0$ (`multiplier_pos`).

Let the natural number $p$ be coprime to $n$. As $d_i\mid n$, it is
coprime to $d_i$. `DiagramRootCase.coprime_normFactor` splits on the row: in three
rows $m_i=1$; in the row `typeTwoPlus` one has $m_i=2$, and since this row
is not `typeOne` the table gives $2\mid d_i$, so $p$ is coprime to $2$.
Coprimality with both factors gives coprimality with $k_i$
(`coprime_multiplier`, by `Nat.Coprime.mul_right`).

## Image of the coroot

For `π_f_e₂_coroot`, rewrite with the hypothesis `secondCoroot`, then
`π_diagramNorm`, then `firstCoroot`:

$$
  \pi f e_2(b_i^\vee)=u_i m_i\,\pi\bigl(N_{d_i}\alpha_i^\vee\bigr)
  =u_i m_i d_i\,\pi(\alpha_i^\vee)=m_i d_i\,e_1(a_i^\vee)
  =k_i\,e_1(a_i^\vee),
$$

the last two steps comparing natural number scalars by `ring`.

## The Cartan relation

For `cartan` fix $i,j$ and put $x=f e_2(b_j^\vee)$ and $y=k_j a_j^\vee$.
The previous formula for $j$ and additivity of $e_1$ give
$\pi(x)=e_1(y)$. The hypothesis `firstRoot` for $i$ at this pair, together
with `diagramRootSum_f`, gives

$$
  k_j\,\langle a_i,a_j^\vee\rangle=v_i m_i d_i\,\alpha_i(x).
$$

The hypothesis `secondRoot` for $i$ at $b_j^\vee$ gives
$\langle b_i,b_j^\vee\rangle=v_i\,\alpha_i(x)$, so

$$
  k_i\,\langle b_i,b_j^\vee\rangle=m_i d_i v_i\,\alpha_i(x),
$$

and the two scalars agree by `ring`.

`diagramRootScale` combines `multiplier_pos`, `coprime_multiplier`,
`π_f_e₂_coroot` and `cartan` into the four conjuncts of the statement.
