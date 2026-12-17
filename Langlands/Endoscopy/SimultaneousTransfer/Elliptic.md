# The cuspidal piece of simultaneous transfer

This module separates the pointwise inversion and local comparison inputs
at the bottom of the filtration in Mœglin–Waldspurger (MW), *Stabilisation
de la formule des traces tordue*, vol. 1,
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
I.4.9 pp. 91–94, I.4.11(i) pp. 95–96 and I.4.12 pp. 97–101.
It gives two conditional statements using the [orbital quotients and
rows](../SimultaneousTransfer.md). Their hypotheses isolate work needed
for a nonarchimedean realization in characteristic zero.

For a diagram $D$ with rows $m$, `D.Regular m` indexes pairs $j=(e,\delta_1)$
of an elliptic datum and a selected strongly ambient-regular auxiliary
point. Write $R_j(f)$ for `regularRow` on a source test and $S_j(y)$
for `regularEval` on a family of stable classes. If $T$ transfers, then
$R_j(f)=S_j(T[f])$.

## Detection

`EllipticInversion` asks for a set of source orbital coordinates detecting
zero on cuspidal classes. Each of these orbitals must be a finite linear
combination of the $R_j$ on **all** source tests. The intended set uses
elliptic strongly regular points. An orbital which vanishes identically
admits the zero combination. For the other points the coefficients should
come from the inverse transformations of I.4.9 (4)–(5), pp. 91–92,
with the same measures as the rows, as used in I.4.12 pp. 97–98.
`EllipticDetectionStatement` asks that the kernel of $T$ on cuspidal
classes be zero under these assumptions. Indeed vanishing of the transfer
kills every row and hence the detecting orbitals.

## Local comparison and gluing

The space $\Omega$ in the intended application is the space of stable
classes of elliptic semisimple elements, including the singular classes.
The map $\pi$ should give the corresponding class of I.4.9 (6)–(7),
pp. 92–93, wherever defined on the elliptic locus. Use `none` elsewhere.
`over` selects the indices sent to `some` class in the given set.
`LocalComparison` requires three properties.

* For every automorphism-fixed stable cuspidal family $y$, all indices
  with $S_j(y)\ne0$ lie over a compact set. This includes vanishing at
  indices sent to `none`.
* At each $\eta\in\Omega$ a compact open neighborhood $U$ admits a
  source test $f$ with cuspidal class such that $R_j(f)=S_j(y)$ over
  $U$, for all data simultaneously. This is the local input on p. 100.
  The route in MW uses elliptic inversion on regular support, descent to
  Lie algebras, the automorphism actions in (6)–(8), Fourier comparison
  and isolation of one summand as in (9)–(11). The compact open version
  requires suitable neighborhoods in the class space.
* For any test with cuspidal class one can cut its rows down to any compact
  open set, retaining cuspidality and setting every other row to zero.
  This is a localization requirement on source tests.

The statements take these properties as inputs. In particular the
support, germ and cutoff assertions require separate geometric arguments.
The role of compactness is to obtain a finite cover by solution patches.
Starting with the zero test, one can correct the error on each patch by
cutting down the difference of its local solution and the accumulated
test. Earlier equalities persist on overlaps. Off the union all desired
values and all corrections vanish. `CuspidalGluingStatement` asks for
$D.\mathrm{cuspidalTarget}\le T(D.\mathrm{cuspidal})$ by this principle
and stable determination on the selected rows. The reverse inclusion
uses the constant terms and automorphism actions separately. Neither
statement requires any assertion about the range of $T$ on the entire
source.
