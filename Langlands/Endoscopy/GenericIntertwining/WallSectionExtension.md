# Removing a singularity in one wall coordinate

The analyticity assertion in Arthur, *The Endoscopic Classification of
Representations*, §2.3, Proposition 2.3.1, involves several parameters.
For a single adjacent pair one can ask whether the quotient on the compact
subgroup depends on just one complex coordinate. This module gives an
internal criterion for that situation. It does not assert such dependence
for any particular parabolic pair.

## Hypotheses

Fix a parameter \(t\), an open neighborhood \(U\) and an open set
\(O\subseteq U\) dense in \(U\). Let \(\theta\) be analytic on \(U\)
with \(\theta(t)=0\), nonzero on \(O\), and \(\theta(U)\subseteq D\).
For a family \(f\) of sections of the target induction, the two conditions
used here are the following.

* `WallExpansion` gives a finite sum
  \(f(s)=\sum_i a_i(\theta(s)) B_i(s)\) on \(O\) with flat \(B_i\).
  Each \(a_i\) is meromorphic at zero and analytic at every other point
  of \(D\).
* `BoundedSectionTests` requires that for each nonzero section at \(t\)
  some complex linear functional on functions on \(K\) detect its
  restriction and remain bounded on the restrictions of \(f(s)\) for
  \(s\) in a subset of \(O\) accumulating at \(t\). The functional, bound
  and subset may depend on the section to be detected.

`boundedSectionTests_of_curve` transfers the fixed-space `BoundedTests`
of `RemovableEntry` along a curve tending to \(t\) and eventually in
\(O\) on a punctured neighborhood of zero. The curve uses flat pictures
for both parabolics. An arbitrary test on the target fiber at zero extends
to a test on functions on \(K\) via a linear left inverse to restriction.
Flat transport preserves that restriction. This allows the use of
`CompactTesting.AdjointTests.bounded` when the adjoint, normalizer and
product hypotheses of that result are known.

## Proof

Take the finite span \(W\) of the \(B_i(t)\). The restrictions to \(K\)
identify the sum on \(O\) with the restriction of the one-variable
function \(F(z)=\sum_i a_i(z)B_i(t)\) at \(z=\theta(s)\). By continuity
of \(\theta\) and nonvanishing on \(O\), each bounded test gives a
frequently bounded scalar test of \(F\) in the punctured neighborhood
of zero. The tests are meromorphic there by the finite expansion.
`CompactTesting.Separates.extend` gives a regular extension at zero
agreeing with \(F\) at every nonzero argument.

To keep \(O\) and \(U\) unchanged, choose a basis of \(W\) and extend the
coordinate functionals to the whole vector space. Applied to the regular
extension, these coordinates are analytic at zero. At each nonzero point
of \(D\) they are analytic by the original expansion. The basis
reconstructs \(F\) for every nonzero argument. Extend the basis vectors
flatly, compose the new coordinates with \(\theta\), and use Iwasawa
restriction to recover the asserted equality on \(O\).
This proves `WallExpansion.remove` assuming target Iwasawa decomposition
and flat extensions.

`SameLeviFamily.hasNormalizedEntryAt_of_wall` applies this argument to
the image of each flat input under \(r^{-1}J\) for unramified twists.
With height data for the source and target, `FlatSectionExtension`
then supplies the holomorphic intertwiner. A common \(O,U,\theta,D\)
is required for the inputs, while their expansions and tests can differ.

## A criterion using a curve

`SameLeviFamily.hasNormalizedEntryAt_of_curve` extracts the expansions
from meromorphy on a curve \(\sigma\) tending to \(t\) at zero. Assume
that \(\sigma(z)\) belongs to \(O\) for all sufficiently small nonzero
\(z\), and that for every flat input the compact restriction of the
normalized image at \(s\in O\) agrees with that at
\(\sigma(\theta(s))\). The assumptions on the curve are `MeromorphicEntry`
for the unnormalized family, meromorphy of its scalar normalizer at
zero and `BoundedTests` for the normalized family in the flat pictures.

In `MeromorphicEntry.wallExpansion` the common entire denominator of
the entry is nonzero on a sufficiently small punctured neighborhood.
There the inverse of the normalizer is analytic after further shrinking,
by meromorphy at zero. These two conditions determine an open neighborhood
\(D\) of zero independently of the input. Multiplying the numerator
coefficients by both inverses gives the desired one-variable coefficients.
Extend the numerator sections flatly from \(\sigma(0)\) to the whole
parameter space. Equality on \(K\) then gives the expansion by Iwasawa
decomposition. Intersect \(U\) and \(O\) with the open neighborhood
\(U\cap\theta^{-1}(D)\). Density persists, and the curve still lies in
the resulting agreement set near zero on the punctured plane.
