# Variation by multipliers on semisimple parts

In the proof of Lemma 7.2 of *A stable trace formula I. General expansions*,
§7, p. 96, Arthur varies the test function to pass from expansions to
identities between coefficients. `TestMultipliersStatement` gives a
sufficient local criterion for this step in `GeometricLocalization`.
The criterion is a deduction suggested by the support and distribution
conventions in §1, pp. 15–18.

Fix a basis `D` on the height domain with a `RegularNormalization` `N`.
For each geometric semisimple part $p$, let $X_p$ be `heightLocus`, the
inverse image of its locus on the disjoint union of components. Use a
unital complex algebra of functions on the height domain subject to the
following hypotheses.

* Pointwise multiplication carries tests to tests. For every strongly
  regular stable sum of `N`, the multiplier has a common value on all
  conjugates of the chosen lifts entering that sum.
* For distinct $p,q$ some multiplier is one on $X_p$ and zero on $X_q$.
* For an invariant basis distribution $d$ over $p$ and a multiplier $a$
  vanishing on $X_p$, some $n$ satisfies $d(a^n f)=0$ for every test $f$.
  This local finite order hypothesis allows radial derivatives at infinity
  as in §1, pp. 17–18. No uniform bound on their orders is required.

The conclusion is `LocalVariation` in the orbital range. Given $p$ and
$f$, on any finite list of invariant basis elements one can reproduce the
values of $f$ over $p$ and set the others to zero. The supports have one
bounded envelope for all lists. If $f$ is stably null, the interpolating
tests are stably null too.

The elliptic conclusion has the extra hypothesis `AdmissibleGerms`.
For an admissible part and an arbitrary test $f$, this requires an
admissible test $g$ with the support of $f-g$ disjoint from the locus,
preserving stable nullity when it holds. Then interpolation can be done
with admissible support. Existence of such germs and the multiplier
hypotheses are external local inputs to this criterion.
