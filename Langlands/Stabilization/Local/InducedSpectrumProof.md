# Proof by summation on projected fibres

`Langlands.Stabilization.Local.EndoscopicSpectrum.Projection.inducedSpectrum`
proves [`InducedSpectrumStatement`](InducedSpectrum.md): `projection` proves
`ProjectionStatement` and `inducedSum` proves `InducedSumStatement`. This is
the induced character argument of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.3.6, printed
p. 967 (source identifier `moeglin-waldspurger-2016-twisted-stabilization-2`).
The proof below is the one implemented in Lean.

## Pulling back along the projection

The definition `pull` sends a point of the complex torus of $\Lambda$ to the
point of the torus of $\Gamma$ obtained by composing with $p$: the point of
a parameter $l$ goes to the point of $l\circ p$. `pull_contour` shows that it
carries the imaginary contour at the class of $\mu$ to the imaginary
contour at the class of $\mu\circ p$, using `contour_zero_mk`.
`pull_regular` shows, by induction in the generated algebra, that composing
with `pull` sends regular functions on the torus of $\Gamma$ to regular
functions on the torus of $\Lambda$; the monomial of $y$ goes to the
monomial of $p(y)$. `pull_rational` transports a coroot-rational function:
the factor $(y,c)$ of its denominator goes to $(p(y),c)$, and `Rays` shows
that $p(y)$ is nonzero and a positive multiple of an allowed target coroot,
since $y$ itself is a positive multiple of a nonzero source ray. The new
denominator is the old one composed with `pull`.

## Fibre sums

`series_push` compares Fourier series: the Fourier series theorem gives
summability of the lower series at the class of $\mu\circ p$ (by
`rapid_summable`, with $\Gamma$ full), and `HasSum.tsum_fiberwise` regroups
it along the fibres of $p$ on heights, the phase being constant on each
fibre. So the series of `push c` at the class of $\mu$ is the lower series
at the class of $\mu\circ p$.

On the fibre over $x$, the second projection $b$ is injective, since the pair
$(p,b)$ is. So `bound` finds a finite set $S$ of size at most $|K|$ in the
fibre, consisting exactly of the heights whose image under $b$ lies in $K$.
`push_rapid` bounds the projected sequence: for a linear form $l$ and a
power $N$, take a rapid decay bound $C$ for the lower sequence at $l\circ p$;
on the fibre over $x$ only the terms in $S$ can be nonzero, and
$|l(x)|^N\|c(y)\|\le\max(C,0)$ for each of them, so $|K|\max(C,0)$ bounds
$|l(x)|^N\|(\mathrm{push}\,c)(x)\|$.

## The compact slice

`off_support` shows that the lower component at a height $y$ with
$b(y)\notin K$ is zero: by `Geometric.eval_component` its orbital value at
an index of height $y$ is the value of $q$ there, which vanishes by
hypothesis, and its other orbital values vanish, so `orbitalQuotient`
applies. `slice_push` shows that the slice $f_x$ is the sum of the lower
components at the heights of $S$, by comparing orbital values: at an index
whose projected height is $x$, either its height lies in $S$ and exactly one
term contributes, or its value under $q$ is zero; at any other index both
sides vanish. Applying the character $T$ gives $T(f_x)$ as the sum of the
lower coefficients over the fibre, which is (3).

`projection` combines these: (3), rapid decay by `push_rapid` (the lower
coefficients vanish where $b\notin K$ by `off_support`), the rational
extension given by composing the lower one with `pull`, and the identity of
Fourier series by `series_push`. The rational extension restricts to the
projected series on the imaginary contour by `series_push` and
`pull_contour`.

## The finite sum

`inducedSum` writes the upper coefficients as the finite sum of the scaled
sequences $d_L f_L$. A term with $d_L=0$ is zero; for the others the
hypotheses give good sequences. The good sequences form the submodule
`EndoscopicSpectrum.sequences`, so the sum is good. `rapid_summable`
exchanges the finite sum with Fourier summation, and the pullback identity
for each $L$ with $d_L\ne0$ gives the last sum formula on p. 967.
