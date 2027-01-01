# Interpolation of stable geometric linear forms

In *A stable trace formula III. Proof of the main theorems*, §3, pp. 36–38,
Arthur passes from local stable germs in (3.7) to an almost compact
function by means of a compact modification. This module isolates the
interpolation and singular extension for the **modified** values. It
allows the compact representative to vary with the parameter, even
among parameters of the same height.

Write $H$ for the auxiliary height data on a stable space $Y$. A form
$l$ on the stable geometric distributions has regular values
`H.atRegular l`, obtained by applying $l$ to each regular evaluation.
The identity `pairing_fibre` expresses the pairing of an orbital
function with a distribution supported over $c$ by just the slice at
$H(c)$. Indeed all other terms of the height sum vanish. Consequently
the form given by any such orbital function has height representatives.

`H.HasLocalRepresentatives Ω l` means that for each parameter $c$ there
is a single compact class giving $l$ on every geometric distribution
supported over $c$ and giving `H.atRegular l` on points of $\Omega$
with parameter sufficiently close to $c$. The condition is additive.
The module gives two ways to obtain it.

* `HasHeightRepresentatives.localize` uses the representative at
  $H(c)$ throughout a neighbourhood where the height is constant.
* `HasLocalRepresentatives.of_germsOn` applies the local germ condition
  for a distribution map $I$ to the test $q(H(c))f$. If $U$ agrees with
  $I$ on stable geometric arguments, `byStableHeight_fibre` identifies
  both the singular values at $c$ and the nearby regular values of the
  projected form `((H.byStableHeight q U).flip f)` with those of $I$
  at that test. Again the height is locally constant.

Two consequences give the interpolation argument.

* `extend` identifies $l$ with the full pairing of an orbital function
  if their regular values agree on a separating set $\Omega$. Here
  separation means that the evaluations on $\Omega$ distinguish compact
  orbital classes. On each parameter fibre the representative of $l$
  and the height slice of the function agree on nearby points of
  $\Omega$, since the height is locally constant. `germ_eq` gives
  equality on that fibre. Additive induction over fibres gives equality
  for every stable geometric distribution.
* `glue` interpolates regular values on an indexed family in $\Omega$
  if the points with nonzero values lie over a compact set of parameters.
  Each local representative works throughout an open neighbourhood of
  the corresponding parameter. `glueEvaluations` combines these local
  classes using the projections on the parameter space.

For `FullCentre.interpolate_forms`, let $l$ vary linearly with an input
$f$. Assume local representatives, the inverse central character law on
a shift-invariant separating set, and a compact bound on the parameters
of the nonzero regular values over a height section, separately for
each $f$. The theorem uses a locally constant character, compact central
fibres and `H.HeightComparison D` for the full and projected heights.
Gluing on the section
and applying `realize_compact` gives a class in `Z.compactOrbital h`,
represented by a uniformly smooth test compactly supported modulo the
full centre. The extension lemma gives the required evaluation on all
stable geometric distributions. `pairing_ext` proves additivity and
homogeneity of the resulting assignment, independently of the choices
of compact representatives.
