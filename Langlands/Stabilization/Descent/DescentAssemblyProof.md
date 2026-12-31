# Reordering the unipotent evaluations in VII.8.1

`descentAssembly` proves `DescentAssemblyStatement`. It compares the sum
of the expressions in VII.5.9(2), p. 833, with the rational sum in
VII.8.1(1), pp. 916–917, of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2. Both sides omit the common scalar
$|W^G(\mu)|^{-1}|\operatorname{Fix}^G(\mu,\omega_{\bar G})|^{-1}$.
Multiplying the equality by it requires no nonvanishing hypothesis.

## Expanding the local terms

Given the stabilizer inclusion, finite index and finite conjugacy cover,
`DescentRepresentativesStatement` supplies a finite system $R$ for the
rational double classes unramified away from $V$. Fix **any** such system
and a `Family` on it. For an endoscopic index $h$, let $S_h$ denote
`Occurrence.unipotent`. This form evaluates the recursive coefficient
`GeometricCoefficients.System.Parameters.SA` at the parameter of the
identity using the chosen linear lift of stable tests. Write $l_h$ for
`Occurrence.factor`, the product of the inverse Tamagawa number and the
Weyl group order.

`expand` applies `DescentUniformStatement` to the finite collection of
pairs $(h,x)$ with $x$ a profile relevant for $h$ at $V$. The first
evaluation, volume ratio and local index identification come from
`Family.Comparisons`. Its remaining condition gives eventual agreement
of the row weights with the common character value
$w_{d,a}=\omega(s(W,d,a)b(W,d))$. Intersect these conditions for all
pairs with the uniform bound on $W$.

For such $W\supseteq V$, group the factors $C$ and $c(x)$ in `localSum`
and apply the scalar identity to $S_h$. Distributing $l_h$ over the sum
of lifts gives `term` for each triple $(h,x,d)$,

$$
  l_h\left(m_d\left(|U[W,d]|^{-1}
  \sum_{a\in U[W,d]} w_{d,a} S_h(f_{h,x,d,a})\right)\right),
$$

where $m_d$ is `Volume.mass` and $f_{h,x,d,a}$ is the transferred test
of the row at $(h,x)$. The lift $d$ includes the equation $p(d)=x$ for
its profile $p(d)$ at $V$.

## Changing the index

`changeIndex` sends a pair $(d,h)$ with $h$ relevant at every place for
$d$ to $(h,p(d),d)$. In the reverse direction, the fibre equation gives
relevance at $V$ for the actual profile. Every $d\in R$ belongs to
`outside V`, so `DescentRepresentativesStatement` with `GoodAway` extends
this to relevance everywhere. Substituting the fibre equation and using
proof irrelevance proves the inverse laws. Empty fibres require no choice.

`reorder` uses `Fintype.sum_sigma'`, the equivalence of indices and
`Fintype.sum_sigma` to put $d$ first. With $d$ fixed, `exchange`
distributes multiplication and swaps the two finite sums over $h$ and
$a$. The mass, normalizing cardinal and character are independent of $h$.
The inner sum is now precisely `Family.X`,

$$
  X(W,d,a)=\sum_{h\in\operatorname{Indices}(d)} l_h S_h(f_{h,p(d),d,a}).
$$

This proves the equality with `Family.rationalSum` under the supplied
comparisons. Identifying the two sums with the geometric distributions
and proving independence of the chosen linear lifts are separate questions.
