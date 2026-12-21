# A joint measure from Iwasawa coordinates

`parabolicComparison` proves [ParabolicComparisonStatement](ParabolicComparison.md).
Fix the measures and stabilizer identification in `ParabolicMeasures`, and let
$A$ fix $p$ and $H$ fix $j(p)$. Write
$$
 S=(A\backslash M)\times U\times K,\qquad
 \sigma=\nu_A\otimes(du\otimes dk).
$$
For $s=(Am,u,k)$ let $y=m^{-1}pm$ in the twisted Levi space. Define
$n_y(u)$ by $u^{-1}j(y)u=j(y)n_y(u)$, the identity `ParabolicChart.conj_U`.
The two maps on $S$ are
$$
 q(s)=H i(m)uk,\qquad c(s)=(Am,n_y(u),k).
$$

## Continuity and orbit points

Continuity of multiplication on $U\times K$ gives continuity of $q$ by
`continuous_quotientProductMap`. For $c$, the issue is joint continuity as
$y$ varies. In `ParabolicMeasures.continuous_change` the orbit map $Am\mapsto y$
is continuous by the quotient topology. The closed embedding
$(y,n)\mapsto j(y)n$ sends $(y,n_y(u))$ to $u^{-1}j(y)u$. This last expression
is continuous by `continuous_j` and `continuous_conj`. Since the embedding
induces the topology on its domain, the pair $(y,n_y(u))$ varies continuously.
Its second coordinate gives the middle coordinate of $c$.

Evaluating the ambient orbit map at $q(s)$ on a representative gives
$$
 (i(m)uk)^{-1}j(p)(i(m)uk)=k^{-1}j(y)n_y(u)k.
$$
This is `ParabolicChart.conj_iuk`. The right side evaluates `point` at $c(s)$.

## Pushforwards

Iwasawa integration and the measure preserving identification of $A$ with
$H$ give $q_*\sigma=\nu_H$ by `ParabolicChart.quotientMeasure`. Thus
$q_*(a\sigma)=a\nu_H$.

For $c$, write $a\sigma=\nu_A\otimes a(du\otimes dk)$. On each fiber over
$Am$, `Jacobian` gives $(n_y)_*du=a^{-1}du$. The map on $U\times K$ is
$n_y\times\mathrm{id}_K$, so `Measure.map_prod_map` gives
$$
 (n_y\times\mathrm{id}_K)_*\bigl(a(du\otimes dk)\bigr)
 =a\bigl((a^{-1}du)\otimes dk\bigr)=du\otimes dk.
$$
The cancellation holds in the extended nonnegative reals because $a$ is
positive and finite. `MeasurePreserving.skew_product` integrates these fiber
identities over the identity map on $A\backslash M$, giving $c_*(a\sigma)=\sigma$.

Let $d(Am,n,k)=(Am,n)$. Reassociating the product with
`measurePreserving_prodAssoc` and applying `Measure.map_fst_prod` gives
$d_*\sigma=dk(K)(\nu_A\otimes du)$. Thus for any measure preserving $f$
from this marginal to $(Z,\mu)$, the composite $f\circ d\circ c$ takes
$a\sigma$ to $\mu$. The map `pair` is the measurable pair
$(q,f\circ d\circ c)$. Composing its pushforward with each projection by
`Measure.map_map` gives exactly the marginals $a\nu_H$ and $\mu$ in `Joint`.

## Relation to weighted orbital integrals

The argument isolates the unipotent substitution following (6.2) in Arthur,
*The local behaviour of weighted orbital integrals*, pp. 251–252. It gives a
common measure for comparing coordinates as in (4.1)–(4.3), pp. 240–241.
In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196, the shifted orbital integral is written on the
stabilizer quotient before descent. Here the point $p$ already includes the
shift. The scalar $a$ in Lean denotes the commutator Jacobian. The proof
assumes this Jacobian and the Iwasawa formula and treats a single point,
leaving the limit in the shift outside its scope.
