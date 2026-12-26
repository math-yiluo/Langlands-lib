# From a parabolic integral to a measured induction row

This is a measure comparison for the unipotent induction in J. Arthur,
*A stable trace formula I. General expansions*, §2, pp. 30–34, with the
quotient measure normalization of §1, pp. 18–19, (1.4).

Fix the Levi induction `I`, a source series `Q` and a rational label `y`.
`ParabolicFactors` specifies a topological decomposition $P=MU$ inside
the target height group, a compact $K$ with $PK$ equal to that group,
and the unimodularity and Haar data for `ParabolicConjugacyMeasureStatement`.
`LeviInduction.Parabolic` includes a closed embedding $e$ of the source
height group into $M$. There is an injection from $M$ into the full product
of the source components extending the inclusion of the source height
group. The image of the source representative under $e$ agrees with the
rational image of its unipotent factor. In `lift` a central adjustment in
the full product lifts the conjugation action of any element of $M$.

Write $x$ for the source height representative. `Normalized` requires for
each test $f$ one representative $g$ of its constant term with
$$
 g(a)=\int_U\int_K f(k^{-1}e(a)uk)\,dk\,du,
 \qquad a=t^{-1}xt
$$
for source height elements $t$. This equality on unipotent conjugates
specifies the normalization needed here. The choice of measures compatible
with the constant term is an input.

`induced` is the image of the product of `onLevi`, $du$ and $dk$ under
$(m,u,k)\mapsto k^{-1}muk$. `radicalMeasure` constructs the corresponding
`RadicalMeasure` as follows.

* The source series supplies convergence. The hypothesis of tests
  continuous and nonzero at each individual point gives compact finiteness
  on $M$. The quotient image is nonzero, invariant and carried by one class.
* `ParabolicConjugacyMeasureStatement` gives compact finiteness and
  invariance of the induced measure. Its invariant null-set criterion
  transfers the given almost-everywhere open intersection property on
  $e(x)U$ to the group, using measurability of `cells`.
* `integrable_cells` gives absolute convergence for the target tests.
  The iterated integral formula and `onLevi_eval` identify the integral
  with the source orbital integral of $g$. For any other representative
  of this constant term, `I.evaluates` gives the same invariant value,
  and the fixed quotient ratio gives the same measured value.

The construction uses `UnipotentBoundedStatement`,
`UnipotentRadicalSupportStatement`, `ConjugacyMeasureStatement` and
`OrbitalMeasureExpansionStatement` for the two measure comparisons, and
a target series with finite label type. Existence of the parabolic data,
nonvanishing tests, normalization and almost-everywhere support along the
radical are separate from this construction.
