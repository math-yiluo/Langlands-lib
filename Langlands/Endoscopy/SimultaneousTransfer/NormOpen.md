# From a regular open in the pinned torus to dense norm rows

The geometric matching rule of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.8, pp. 11–12, uses the map between
pinned tori over the algebraic closure. The reduction here gives a
sufficient condition for the [density input](NormDensity.md) used with the
regular matching equations of I.2.4, pp. 34–35 and I.3.3, p. 60.

`NormChart.RegularTorus` asks for a nonempty Zariski open of the pinned
source torus on which the points $t$ give strongly regular elements $te$.
More precisely each of these elements must admit a `RegularModel` for the
given twist. This is a hypothesis throughout the argument.

## Geometric points

Over an algebraically closed field `open_lifts` applies Chevalley's theorem
to a dense open in the domain of a dominant morphism. Its image is dense
and constructible, so contains a nonempty open. Every rational point in
this smaller open lifts to a rational point of the prescribed open, by
choosing a closed point of the corresponding open of the fibre.

`norm_open` applies this to the torus map $\xi$. Every closed point of the
target torus lifts by surjectivity on geometric points, which gives
dominance. The given open is dense by irreducibility of the source torus.

`NormChart.strong_open` then uses dominance of conjugation from the product
of the target group and its maximal torus. The inverse image of the open
obtained above under the second projection is dense since the projection is
smooth. Applying `open_lifts` again gives a nonempty open of ordinary
conjugates $g\xi(t)g^{-1}$. Right translation by $e'$ gives the desired
open of twisted elements. Indeed the twist at $e'$ is trivial, so the
translated point is the twisted conjugate by $g^{-1}$ of $\xi(t)e'$ in the
[chart convention](GeometricNorm.md). Its geometric source witness is $te$.

## Rational points over the local field

`NormData.strong_open` projects this open from the algebraic closure to the
base. The projection is open. Over a rational point its fibre has a single
underlying point, so membership in the projected open puts the entire
geometric section in the original one. `NormData.dense_of_regularTorus`
uses smoothness and connectedness of the reductive target and
`rationalLocalDensity`. The inverse image of the projected open is
analytically open and meets every nonempty analytic open since the latter
has Zariski dense image. This proves density of the interior of the strong
norm locus under `RegularTorus`.
