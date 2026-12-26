# Noncentral comparison by test functions

Arthur, *A stable trace formula II*, §2, pp. 24–25, passes from
coefficient assertions to forms and back using *A stable trace formula
I*, §7, Lemma 7.2. There is a reversal in the printed test condition on
p. 25. Vanishing on the noncentral indices would leave the central terms
uncontrolled by Proposition 2.1. `AwayFromCentre` requires vanishing
on **central** semisimple parts. The proof below specifies where that
condition is used.

* `AwayFromCentre.extended` evaluates a transfer row in the ordinary
  basis. Every entry in a central row vanishes on such a test.
* `NoncentralComparison.forms` compares the invariant and endoscopic
  expansions term by term. A nonzero evaluation on an admissible test
  forces admissibility by Weyl constancy and localization. Central
  terms vanish by the test condition. In the quasi-split residual, stable
  terms vanish on stably null tests and the remaining noncentral terms
  vanish by the support assertion.
* `VariesAway` describes bounded local interpolation by a class of tests
  at admissible parts containing a noncentral label. The interpolation
  preserves stable nullity. `isolate` uses local finiteness to prescribe
  the finitely many evaluations needed to isolate a single block.
* `VariesAway.extract` applies isolation to the invariant block minus the
  proper block. In the non-quasi-split case equality on tests makes this
  difference zero on the required parts. In the quasi-split case equality
  of the ordinary coefficients follows from the recursion. The difference
  annihilates the stable kernel, so the stable span condition kills its
  coordinates outside the stable basis. A noncentral extended index
  supplies a noncentral ordinary label in its own block by its transfer row.

The two directions permit different test classes. In particular, the
extraction only needs the form identities on a class with `VariesAway`.
Existence of appropriate local test lifts is a separate hypothesis.
