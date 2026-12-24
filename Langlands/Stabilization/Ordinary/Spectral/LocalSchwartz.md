# Local Schwartz classes and height norm bounds

Arthur, *A stable trace formula III*, proof of Lemma 4.3, pp. 56–58
and 59–60, uses rapid decay of local coefficients in the height
variable. Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.7, p. 951, (1) and (3), require rapid decrease
of the sliced coefficients for every tempered $\omega$-representation.
The Library tests decay by powers of real linear forms in
`Local.Schwartz.FourierSeries`. The module `Local.Schwartz.Coefficient`
applies this convention to slices of almost compact orbital classes,
using a family of linear functionals on compact orbital classes.

`rapid_iff_linear` identifies `Rapid` with `RapidlyDecreasing` on any
additive subgroup of a finite-dimensional real normed space. The
operator norm gives the bound for each linear form. Conversely, choose
a basis with coordinate map $e$ into a finite product with sup norm.
When $\|ex\|\le 2$, take $b=1$ and use the coefficient bound of order
zero. Otherwise choose an absolute coordinate $b>\|ex\|/2$ and use its
linear form bound. In both cases
$$
  1+\|x\|\le (1+2\|e^{-1}\|)b.
$$
Adding the absolute values of the finitely many bounds gives one
constant for every height at the chosen order.

For an `OrbitalChart` with discrete height group,
`finite_compact_coefficient` chooses a compact test representative.
Its locally constant height map has finite image on the topological
support. Outside this image the slice vanishes pointwise, hence its
compact orbital class and every evaluation vanish.

`rapidCharacters` is the submodule of linear functionals on compact
orbital classes giving rapid coefficients on a fixed almost compact
class. Closure under addition and scalar multiplication follows from
the triangle inequality and norm multiplicativity. Thus
`rapid_of_schwartz_span` passes the Schwartz bound to the complex
span of the specified family. `rapid_of_compact_sub` combines this
with finite support for a compact class minus a Schwartz correction.
The Schwartz property of the correction and membership in the
character span are hypotheses.
