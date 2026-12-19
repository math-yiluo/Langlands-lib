# Central pullback on rational and stable orbital integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4, pp. 34–35, define the twisted orbital integral and the stable sum
used in transfer. For the shifts of II.4.8, p. 309, the test paired with
$z\gamma$ is obtained from $f$ by $f^z(x)=f(zx)$. This module constructs
the two [orbital translations](ShiftTransport.md) with that test map.
The constructions work on the Levi regular indices. Preservation of any
smaller matching locus used for transfer is a separate condition.

## Measures and representatives

`OrbitalTranslation.Orbit` at $x$ specifies a subgroup $H$ of the
centralizer, its Haar measure and a compatible quotient measure for the
given Haar measure on $G$, together with a scalar $d_x$. The intended
choices are the rational points of the connected centralizer and
$d_x=D(x)^{1/2}$. Its `value` uses
[the character-weighted integral](../SimultaneousTransfer/Centralizer.md)

$$
 d_x\int_{H\backslash G}\omega(u) f(u^{-1}xu)\,d\dot u
$$

when $\omega$ is trivial on $H$ and is zero otherwise. The function
realizations `Rational` and `Stable` include convergence and a formula for
each raw orbital form in the given Haar frame. On the rational side there
is one representative per index. On the stable side each point index has
a finite family of representatives with distinct rational orbits and the
orbital form is the sum of their values with trivial character. Applying
this model to a stable class calls for its complete family of rational
classes and their corresponding measures.

`Orbit.Transport` from $x$ to $y=g^{-1}(zx)g$ requires equality of the two
scalars and transport of the subgroup Haar measure by $h\mapsto g^{-1}hg$.
For central $z$, conjugation commutes with $x\mapsto zx$, so the original
subgroup is also contained in the centralizer of $zx$. On the original
quotient the integrands for $(x,f^z)$ and $(zx,f)$ coincide, including the
zero case. Applying `SimultaneousTransfer.orbitalCharacter` to the change
from $zx$ to $y$ introduces $\omega(g)^{-1}$. Solving for the original
integral gives `Orbit.value_left`

$$
 O_x(f^z)=\omega(g)\,O_y(f).
$$

Thus the formula uses the specified subgroup measures and the Weil
compatibility of each quotient measure. There is no further comparison
of quotient measures to supply.

## Constructing the maps

`Chart` embeds the raw tests into functions. `Chart.Preserved` asks that
precomposition by left multiplication preserve the image. Inverting the
embedding on its range gives the linear map `Chart.pull`. The identity
`Chart.pull_mul` records its contravariant order. On Schwartz–Bruhat
functions `Chart.schwartz_preserved` proves preservation by exhibiting
left multiplication as a homeomorphism. For tests compactly supported
modulo a center one can use the general chart with the preservation
condition.

`Covers` requires that each translated representative have a conjugate in
the other family and likewise for inverse translation. `Covers.of_loci`
deduces this when the two families represent all orbits in corresponding
sets. With separation, uniqueness of the index in each orbit makes the
two choices inverse, giving `Covers.reindex`.

* `Rational.translation` applies this bijection to the rational indices.
  Given compatible measure transport, it constructs the permutation and
  the factor $\omega(g)$ for the chosen new representative.
* `Stable.translation` uses injectivity and closure under $z$ and $z^{-1}$
  to permute the points themselves. It then uses `Covers.reindex` on the
  two finite families over each pair of corresponding points. The
  transported integrals agree term by term, so the factor on the whole
  stable sum is one.

Both maps give `OrbitalTranslation` on the original test spaces. Their
actions on the quotient and on distributions are `onTests` and `onDist`
from `ShiftTransport`. The arguments do not construct the centralizer
measures, prove convergence or establish that a given algebraic locus
has the required representatives.
