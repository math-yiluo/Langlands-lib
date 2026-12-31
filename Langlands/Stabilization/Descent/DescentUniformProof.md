# A common bound for the Tamagawa evaluation

`descentUniform` proves `DescentUniformStatement`. It gives the two steps
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.16 and VII.8.1, pp. 915–916, that turn the transfer term
of VII.5.9(2), p. 833, into a weighted sum over rational lifts.

## The equality of transfer classes

For a row $t$, write $D$ for its rational lifts and $P$ for its finite
parameter group. Let $A_d(W)$ be the average over $U[W,d]$ of
`DescentAuxiliary.summand`. The hypothesis `Row.First` gives, for
sufficiently large $W$, the equality

$$
  \operatorname{transfer}_t = r\sum_{d\in D} A_d(W),
  \qquad r=|P|/|D|.
$$

`Filter.eventually_all` combines these equalities over the finite family
of rows. Intersecting with `eventually_ge_atTop V` also ensures $V\subseteq W$.
At any such $W$, the proof casts the real ratio to $\mathbb C$ and
distributes its action over the sum. Write $i_d$ for the rational
component index, $j_d$ for the local component index at $V$, and $b_d$
for the measured lattice covolume. For each $d$, `Row.Ratio` supplies

$$
  r=C^{-1}\tau_d i_d^{-1} j_d b_d^{-1}.
$$

Substitution gives the first conclusion, with $C^{-1}$ outside the sum.

## Cancellation under linear evaluation

Apply an arbitrary complex linear form $S$ to the first evaluation and
multiply by $C c_t$. After distributing over the outer sum, the current
index $d$ witnesses that $D$ is inhabited. Since $P$ is a finite group,
$r\ne 0$. The ratio formula then forces both $C$ and $j_d$ to be nonzero.
Using the given equality $c_t=j_d^{-1}$, `cancel_component_index` rewrites
the coefficient as

$$
  C c_t r=(C C^{-1})(j_d j_d^{-1})\tau_d i_d^{-1} b_d^{-1}
  =\operatorname{mass}(d).
$$

Linearity carries $S$ inside each auxiliary average. Expanding the
summand leaves `Row.weight` times $S$ of `Row.test`. The bound on $W$
works for every $S$. If $D$ is empty, `Row.First` gives eventual vanishing
and neither sum has a term requiring cancellation.
