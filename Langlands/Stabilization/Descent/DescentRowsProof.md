# Comparison of the two transfer sums

`descentRows` proves [DescentRowsStatement](DescentRows.md). The two
changes of variables follow Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.8, pp. 896–899
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The bijections on matching classes and the three identities in
`DescentRows.Laws` are hypotheses. In particular, the proof takes the
outside-place normalization $c$ as given.

## The stable evaluations

For either transfer, `eval_matching` uses `Matching.IsTransfer` to express
the stable evaluation as a row applied to a test. Expanding the linear
combination in `Matching.row` gives a sum of coefficients times orbital
integrals. `Finset.sum_attach` writes it as a sum over the subtype of
indices in the support. This also works for an empty row.

Fix a regular row $x$ of $N$ and write $X$ for its support. By `R.same`,
$x$ is regular for $M$. The bijection `R.back x` takes $X$ onto the support
of the corresponding row of $M$. Pulling the sum back by this bijection
replaces the coefficient and orbital integral by `R.factor` and
`R.integral`, denoted by $\Delta'$ and $J$. The first law gives
$\Delta'(t)=cN_x(t)$. Thus `h₆` and `h₈` give (6) on p. 896 and (8) on
p. 898, respectively,
$$
 B.\mathrm{eval}_x(T[f])
 = \sum_{t\in X}\Delta'(t)J(t)
 = c\sum_{t\in X}N_x(t)J(t).
$$

## The inner change of variables

By `Matching.Determines.eq_of_eval_eq` for $N$, it suffices to compare
stable evaluations. Expand the evaluation of $T_0[f_0]$ by `eval_matching`
and distribute the scalars into both sums. With $a=\texttt{R.ad}\ x$,
`Fintype.sum_equiv` pairs the base term at $t$ with the term of (8) at
$a(t)$. The covariance and orbital transport laws give
$$
 c N_x(a(t)) J(a(t))
 = c\bigl(i^{-1}N_x(t)\bigr)
     \bigl(g^{-1}I_C(a^{-1}(a(t)),f_0)\bigr)
 = (c i^{-1}g^{-1}) N_x(t) I_C(t,f_0).
$$
Here $i$ and $g$ are the character values at $V$. Substituting $a(t)$
undoes the inverse permutation in the orbital argument and leaves both
inverse character values as on pp. 898–899. Separation gives
$T[f]=(c i^{-1}g^{-1})\,T_0[f_0]$ in the stable quotient.
