# Regular orbital integrals with outside Hecke words

`KPRankTwoRegularWordOrbitStatement` concerns a rank-two cover of twist
zero over a number field containing a primitive root of order $n$. At a
finite set $V$, `KPSelectedStarMatch` requires anti-genuineness of the
covering factors and the local star orbital integral identity at every
root with regular power. The two families are extended by their respective
units outside $V$, where all places must be tame.

Take a continuous compactly supported anti-genuine adelic kernel whose
value on a product of pure infinite and finite elements is the product of
an infinite function $b$ and the covering finite tensor. Insert any word of
the three standard tests and their adjoints outside $V$, with the given
local Haar measures. On the linear side take the corresponding finite word
and use `kpArchRegularPullback C b` at infinity. Average over the positive
split centre using a common Haar measure and divide the covering kernel by
$n$ in its average.

`KPRegularOrbitBalance` asserts the following for each rational $x$ with
$x^n$ regular semisimple. One star family and one sufficiently large set of
finite places work for all larger selections $S$ and all systems of orbit
measures and constants satisfying `OrbitEvaluationData` for $S$ and $x$.
On the common orbit of the root,

* the ordinary integral equals the integral of the projected covering test
  at the power,
* the same equality holds with a common weight coming from any one
  infinite place, and
* for a weight coming from $v\in S$, the ordinary integral minus the
  covering integral is the weighted local difference at $v$ times the
  joint infinite factor, all other ordinary finite factors in $S$, and the
  evaluation constant. The two local Weyl multipliers are those of $x$ and
  $x^n$ respectively.

These are identities with Lean's integral convention. The statement does
not assert integrability for arbitrary weights. Its origin is the pointwise
split scalar identity in `KPArchRegularSplitStatement`, together with
`KPRankTwoRegularPowerOrbitStatement`, the insertion formula of
`KPLabelConvolutionWordStatement`, `KPTraceCoverData.jointStandardWord.matching`
and the one-place product formulas of `JointOrbitComparison`.
