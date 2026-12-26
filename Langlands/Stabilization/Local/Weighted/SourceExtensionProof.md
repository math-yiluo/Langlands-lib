# Geometric distributions on almost compact classes

`sourceExtensionLaws` proves `SourceExtensionLaws`, the statement of
`SourceExtensionStatement` for Mœglin–Waldspurger, vol. 1, II.1.6, printed
pp. 197–198. The proof uses only the finite orbit support condition and
finite sums of height slices; write $H$ for the twisted height
`twistedHeight A.α` and $O$ for `sourceChart A`.

**Finite height covers (`cover`).** A set $S$ of rational points meeting
finitely many rational twisted conjugacy classes has its heights in a finite
set $Y$, namely the heights of finitely many representatives. The height is
constant on each class because `heightOrbitCut A Y` is saturated.

**Slice sums (`sliceSum_val`, `cutSum_class`).** For a finite set $Y$ of
heights and an almost compact test $f$, the sum of the slices
$1_{\{y\}}(H) f$ over $y\in Y$ is the compact test equal to $f$ where
$H\in Y$ and to $0$ elsewhere. On orbital classes the sum of the components
`O.component y` over $y \in Y$ is a linear map `cutSum A Y` from almost
compact classes to compact classes, sending the class of $f$ to the class of
this slice sum.

**Extension and restriction (`restrict_cutSum`, `geom_finite`,
`geom_surjective`).** Let $\delta$ be an almost compact geometric
distribution supported on $S$, and let $Y$ cover $S$. The test $f$ and its
slice sum, viewed as an almost compact test, agree on $S$, so
$\delta = \mathrm{res}(\delta)\circ$ `cutSum A Y`. Hence $\delta$ vanishes on
every class whose components at the heights in $Y$ vanish, which is
`FiniteComponents`. Conversely, for a compact geometric distribution $T$
supported on $S$, the composite $T\circ$ `cutSum A Y` is supported on $S$,
because the slice sum of a test vanishing on $S$ vanishes on $S$. It
restricts to $T$, because a compact test and its slice sum agree on $S$.
This gives surjectivity of `restrictGeom A`.

**Injectivity and uniqueness.** `FiniteComponents.ext` in the module
`EquivariantProof` shows that two functionals on almost compact classes with
finite height dependence that agree on compact classes are equal. Applied to
two geometric distributions with the same restriction it gives injectivity.
Applied to an arbitrary functional with finite components extending the
restriction of a geometric preimage, it gives uniqueness of the extension;
existence comes from surjectivity.

**Support on an arbitrary set.** If $\delta$ is supported on $S$, its
restriction is, since a compact test vanishing on $S$ is an almost compact
test vanishing on $S$. If the restriction is supported on $S$ and $f$
vanishes on $S$, then $\delta(f)$ is the restriction evaluated on the slice
sum of $f$ for the finite set $Y$ chosen from the support of $\delta$, and
that slice sum vanishes on $S$.

**Regular evaluation (`regular_geom`, `regular_extension`).** For a regular
point $p$, the evaluation `O.almost.eval p` sends the class of $f$ to the
normalized orbital integral of the slice $g = 1_{\{H(p)\}}(H)f$. Take $S$ to
be the rational twisted class of $p$, a single orbit. If $f$ vanishes on $S$,
the integrand `weightedOrbit` of $g$ vanishes identically on the quotient by
the centralizer, so the square root of the discriminant times the integral is
zero; the evaluation is geometric. If a compact test $g'$ agrees with $f$ on
the height fiber of $p$, the slice of $f$ at $H(p)$ equals the compact cut
$1_{\{H(p)\}}(H) g'$, and `(sourceChart A).atHeight` evaluates it as
$1_{\{H(p)\}}(H(p))\, I(p,g') = I(p,g')$, with $I(p,\cdot)$ the integral
`A.D.normalized A.d p`. Taking $f$ to be the compact test $g'$ itself shows
that the evaluation restricts to `A.tests.eval p`.
