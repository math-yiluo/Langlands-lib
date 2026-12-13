# The trace obstruction at unit energy

Let $Y_i$ be a basis adapted to the Cartan decomposition with signs $s_i$,
and let $B$ be the positive trace form. Consider a `RayleighSystem` with
map $J$ and symmetric operators $T_i(n)$ on a common complex domain viewed
over the reals. Write $L(n)$ for a linear test into a normed space. The
quantity `translatedRayleighEnergy` is
\[
 E_g(n,v)=\sum_i\left\|J\left(\sum_j
 B(Y_j,\operatorname{Ad}(g^{-1})Y_i)T_j(n)v\right)\right\|^2.
\]

`unitFilter_eq_bot_of_translatedRayleighEnergy` assumes that $T_i(n)$ is the
action of $Y_i$ in a representation of the complex enveloping algebra,
scaled by a common complex number $z(n)$ tending to zero along a filter
$P$. The center acts by scalars and $\|J(cv)\|=|c|\|Jv\|$. For each $g$,
assume some real constant $C_g$ gives, eventually along $P$, for all $v$,
\[
 \|Jv\|^2\le e(n)\|Jv\|^2+E_g(n,v)+C_g\|L(n)v\|^2,
 \qquad e(n)\to0.
\]
Then the `unitFilter` for $P,L$ is trivial. In particular these hypotheses
exclude asymptotic unit vectors satisfying all the energy, commutator and
auxiliary tests of `RayleighWordFilter`.

The proof combines the following calculations.

1. On a nontrivial unit filter, `select_wordValues` gives a refinement
   with joint approximate eigenvalues $a_i$ on the unit sphere. Linear
   combinations have the corresponding values. Taking norms and summing
   shows that $E_g$ converges to the squared length of the covector on
   the inversely translated basis.
2. Apply the representation entrywise to `envelopingTraceMatrix` and
   multiply the matrix by $z(n)$. Its entries act by fixed real linear
   combinations of the $T_i(n)$. Substituting $a_i$ gives the regular
   matrix of $X=\sum_i s_i a_iY_i$ by `regularMatrix_signedTraceVector`.
   Thus `hasValue_trace_pow` and `regularMatrix_trace_pow` identify the
   value of the trace of the $m$-th matrix power with the regular trace
   of $X^m$. On the other hand the operator is $z(n)^m$ times the action
   of `tracePowerElement Y s m`, which is central by
   `tracePowerElement_mem_envelopingCenter`. For positive $m$ its image
   on the varying vectors tends to zero after applying $J$. Hence every
   positive regular power trace of $X$ vanishes.
3. By `exists_adjoint_sum_sq_lt_one`, some $g$ makes the limiting energy
   strictly less than one. The inequality above implies the opposite
   since the unit filter imposes $L(n)v\to0$ and $\|Jv\|^2\to1$.
