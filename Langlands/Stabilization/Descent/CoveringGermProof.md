# From vanishing orbital sums to stable germ support

`coveringGerm` proves [CoveringGermStatement](CoveringGerm.md). In
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.9, pp. 831–832, the stable orbital integrals in the product
formula agree near the identity. This proof gives a sufficient condition
for evaluating such an agreement with the first nilpotent tensor of
VI.5.6, pp. 698–699. It uses [the local matching criterion](NonstandardGerm.md)
as a hypothesis, in the setting of matching near zero in VII.9.7, p. 932.

## Replacing the local orbital forms

Write $I_{v,r}$ for the first orbital form at a regular row $r$, and
$q_v$ for the quotient from local Lie algebra tests to their stable
classes. If $I_{v,r}(t)=0$ for all $r\in S_v$, the `NearZero` hypothesis
implies that $t$ matches the second zero test on every row at sufficiently
small common parameter. Using the forward transfer in `LocalConditions`
and the supplied identification of nilpotent duals, `local_zero` applies
`NonstandardGermStatement` to this pair. For every first nilpotent
functional $d_v$ we obtain $d_v(q_v t)=0$, since its transported functional
evaluates to zero on the class of zero.

The hypothesis `ZeroRows` concerns the whole sum

$$
 \sum_j b_j \prod_v I_{v,r_v}(f_{j,v})=0
 \qquad (r_v\in S_v\text{ for all }v).
$$

To preserve cancellation among its terms, `substitute` inducts on the
subset of places where $I_{v,r_v}$ has been replaced by $d_v\circ q_v$.
For the empty set the assertion is `ZeroRows` with the specified sets.
To add a place $a$, fix all the other forms $g_v$ as allowed by the
induction hypothesis and form a single test at $a$,

$$
 t=\sum_j\left(b_j\prod_{v\ne a}g_v(f_{j,v})\right) f_{j,a}.
$$

By linearity, evaluating $t$ at any $I_{a,r}$ with $r\in S_a$ recovers
one of the sums known to vanish. The local result now gives
$d_a(q_a t)=0$, which is the required sum with one more replacement.
After all replacements this is the claim for a pure tensor, since
[`productEvaluation`](NonstandardTensor.md) pairs a pure tensor with a
product test by multiplying local evaluations. The scalar multiple case
follows by factoring the scalar out of the sum. Additivity completes
`PiTensorProduct.induction_on` for an arbitrary tensor.

## Passing to stable classes

Fix a row with `inductionBound r.T < n`. The strict comparison premise
`M.Below n` at this row and its good set of places gives the local
identifications and a tensor $x$ realizing the first chart. Write $q$
for the group test map to ordinary classes, $\pi$ for the further map to
stable classes and $s$ for the chosen section of $\pi$. Put
$A=$ `Ordinary.unipotent` and $c=\prod_v dg_v(K_v)$, so the first
[chart value](NonstandardExponential.md) on $\phi$ is $c A(q\phi)$.

Suppose $\pi(q\phi)$ belongs to `vanishing` for the filter $L$. Use
`Expands` to write $\phi=\sum_j b_j g_j+\rho$, where $g_j$ extends the
product test $f_j$ and $\rho$ has zero exponential germ at every nilpotent
tuple. The chart support hypothesis kills $\rho$. Realization identifies
the remaining value with $\sum_j b_j\langle x,f_j\rangle$, which vanishes
by the product argument. Surjectivity of $q$ therefore gives

$$
 \pi(t)\in\operatorname{vanishing}(L)\quad\Longrightarrow\quad c A(t)=0.
$$

Apply this first to $t=s(y)$ for a vanishing stable class $y$. It shows
that `CoveringGerm.form`, the functional $c A\circ s$, belongs to the
dual annihilator `geometricAt` at $L$. Next take $t=s(\pi(q\phi))-q\phi$
for an arbitrary raw test. Its stable image is zero, so
$c A(s(\pi(q\phi)))=c A(q\phi)$. This gives the raw chart equality,
with the Haar factor intact. These conclusions use the assumed test
expansions and the comparison strictly below $n$.
