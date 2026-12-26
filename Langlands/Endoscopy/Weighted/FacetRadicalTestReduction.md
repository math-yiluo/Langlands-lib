# The radical change of variables from its version at the full fixer

This module proves `radicalMeasure_of_fixerRadical`. The theorem derives
`RadicalMeasureStatement` from `FixerRadicalStatement` in the universes of the
two fields. The reduction has three parts. The first chooses one functional
$w$ for both fields. The second chooses a common grid. The third rescales the
Haar measure on the radical to apply the single-chart statement. This follows
Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.3(7)–(9), pp. 1790–1791. There the cocharacter
defining the parabolic, the grid and the normalization of measures are fixed
before the computation.

## Regularity in the ambient chart

`Chart.Restricts.regularIn` sends `M.RegularIn T z` to
`C.RegularIn T (Lie.targetMapLinear j F z)` for a restriction of charts along
$j\colon M\to C$. One takes the same toral point and the image of the
conjugating geometric point. Extending scalars commutes with the differential
(`lieKernelHomLinear_map`). The differential intertwines the adjoint actions
(`lieKernelHomLinear_adjoint`). The field `Chart.Restricts.expand` sends the
expansion in $M$ to the expansion in $C$ with the root coordinates extended
by zero. For the toral point with zero root part, the extension by zero is
again zero.

## Signs of the functional

Let $\psi$ be a cocharacter in the apartment for a functional $w$ whose
parabolic is represented by the parabolic of `J`. `Inherited.Parabolic.nonneg_iff`
shows that $0\le w(a)$ exactly for the roots $a\in q$. It compares the two
descriptions of the image of the parabolic Lie algebra. One is the field
`lie` of `Inherited.Parabolic`. The other is
`InApartment.mem_range_iff_of_parabolic`. Both are evaluated at the expansion
with a single nonzero root coordinate.

## One field

`Inherited.Parabolic.nonempty_radicalMeasure` builds the structure
`Inherited.Parabolic.RadicalMeasure` for a cocharacter $\nu$ in the
apartment for $w$ whose parabolic is represented by the parabolic of `J`
and whose centralizer is represented by the Levi inclusion `J.l`. It also
takes a grid $c$ containing the depth, the root values of the position and
the valuations of the coordinates.

* The unipotent radical of `J`, composed with the parabolic inclusion,
  represents the dynamic unipotent subgroup of $\nu$
  (`isRepresentedBy_unipotent_of_isUnipotentRadical`).
* By `latticeTopology` the depth-zero lattice is open and compact.
  `UnipotentHaar.isClosed_submodule` makes the Lie radical
  $\mathfrak u$ closed. So the trace of the depth-zero lattice on
  $\mathfrak u$ is a positive compact, and $dN$ is the additive Haar measure
  normalized on it.
* For a Haar measure $du$, the radical mass with trivial translation is
  $du(S_0)$, where $S_0$ is the set of $b$ whose image fixes the position.
  This uses the field `full` of `Inherited.At`. Positivity of the mass
  comes from `FixerRadicalStatement`. The statement is then applied to
  $du_1=du(S_0)^{-1}du$, which gives $S_0$ mass one. The regularity
  hypothesis comes from `Chart.Restricts.regularIn` applied to the Levi
  restriction, together with `J.inclusion`.
* The identity of lower integrals, applied to indicator functions, gives
  $N_*du_1=\kappa\,\iota_*dN$. Here $\iota$ is the inclusion of
  $\mathfrak u$, $N(b)=\operatorname{Ad}(b^{-1})X-X$ and $\kappa$ is the
  ratio of the Levi and ambient discriminant factors. Testing with the
  constant function one shows $\kappa\ne0$: the left side is at least
  $du_1(S_0)=1$. Hence the ambient factor is nonzero.
* For a test $f$ write $g(y)=f(X+y)$, so that
  $f(\operatorname{Ad}(b^{-1})X)=g(N(b))$. The inclusion of $\mathfrak u$ is
  a measurable embedding, so integrability of $g\circ\iota$ for $dN$ passes
  to $g$ for $\kappa\,\iota_*dN=N_*du_1$. It then passes to $g\circ N$ for
  $du_1$ and for $du=du(S_0)\,du_1$. The integrals transform in the same
  way. The required identity follows after cancelling $du(S_0)$ and the
  ambient factor.

## Both fields

`radicalMeasure_of_fixerRadical` first takes, in the field of `J`, the
cocharacter $\psi$ and functional $w$ given by
`Chart.Restricts.exists_direction` for the parabolic of `J`. Then
`Chart.Restricts.pairing_eq_zero_iff` and `nonneg_iff` give the conditions
on the zero and nonnegative roots. The functional is invariant under the
transport (`InApartment.weight_transport`). So the second chart has a
cocharacter $\nu'$ in its apartment for the same $w$
(`Chart.Realizes.exists_inApartment`). The direction of `J'` has a functional
$w'$ with the same signs on the roots. By `InApartment.parabolic_eq_iff` and
`InApartment.centralizer_eq`, $\nu'$ has the same dynamic parabolic and
centralizer as that direction. Hence $\nu'$ satisfies the hypotheses of the
one-field construction for `J'`.

`Chart.Realizes.common_grid` gives one $e$ for the coordinates of both
charts. The grid is
\[
 c=e\cdot\operatorname{den}(d)\cdot\prod_{a}\operatorname{den}(v(a)),
\]
the product running over the whole root index set `D.I`, which is finite. It contains
$d$ and every root value of $v$, and `Chart.Coordinates.Gridded.mono`
enlarges the coordinate grid from $e$ to $c$.
