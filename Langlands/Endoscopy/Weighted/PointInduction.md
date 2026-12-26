# The ordinary germ from selected integrals on Levi centers

The deformations on two centers in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–196 and II.1.7,
pp. 199–203 motivate this construction. The selection by vanishing on
tests and the combination with the invariant cut are internal. The result
is conditional on the pointwise data described below.

## A single interval

Fix an invariant cut with a row $P$, constant terms `InductionRows` and a
source distribution $\gamma$ at label $x$. For $L\le H$, choose an integral
basis of the character lattice of the smaller center and comparisons
`Stages` on regular tests. `Stages.PointTests` specifies the following.

* There are real factors on the restricted characters and centralizer
  root data comparing the original lists with their distinct restrictions
  for every $L\le R\le H$.
* Near one in general position on the source center, the translated
  source fiber has orbital values giving the paired `orbitRows` formulas
  for every $R\le H$ and $B$ with nonzero determinant for $R,L,B$.
* Near one in general position on the smaller center, the classes in $R$
  obtained by translation and induction have `LeviSlices.UnitData` for
  $L\le R\le H$.
* Choose descending measures for the relevant points on $L$. In the
  target fiber over the image of $x$, select their values in
  `Stages.pointValues` for `smallerCoefficient` with the stated factors.
  This tests the family on $[L,H]$ and the unshifted value against a
  single modified orbital integral. If all the selected integrals of a
  test vanish, $\gamma$ must kill its constant term.

The last condition is `ConstantTermRows.Detected`. It does not require
that every orbit in that fiber give the prescribed coefficients.
`center_of_detected` obtains a finite expansion of the induced distribution
in the selected values. The two regular comparisons give transitivity
of induction and its compatibility with translation, hence the desired
`CenterInduction` with precisely these summands.

`induced_of_tests` uses `pair_shift` and `sliced` for the two translated
fibers. For each summand, `coefficient_eq` identifies the induced signed
basis sums with `smallerCoefficient`. The term maps agree with those of
the selected point family. The graph lemma `mem_span_unitIntegralPairs_iff`
now gives the required span membership and limit. Rewriting the sum over
the interval as a filtered sum supplies the last input to `inducedOrbits`.

## The full interval of an invariant cut

Assume a characteristic-zero nonarchimedean local field with residue
characteristic greater than five, `ExponentialBound` and the bound on the
number of absolute roots by its dimension parameter. The comparison uses
`LeviSeparationStatement` and `TwistedRootRestrictionStatement` as
hypotheses. The label spaces are locally compact, totally disconnected
and Hausdorff. The characters are unitary, and `OrbitalTranslation.Motion`
supplies a continuous motion on tests and labels in the specified sense.

`descent_of_tests` takes as generators the values of the chosen source
point measures. On each of them it assumes `originalPairs` at every $H$
and the preceding data for each $\bot<L\le H$. It localizes each point
at its own label, applies `induced_of_tests` to each such interval and uses
`separates` at the source. Then `descent_of_points` gives `UnitDescent`
and the expansion on the whole geometric space with constant the original
top form. The construction does not establish the integral or centralizer
hypotheses for any particular twisted group.
