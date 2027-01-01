# Weighted orbital integrals of distributions under a central covering

`CoverWeightedLaws` gives the identity of the lemma of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.3.3, pp. 348–350,
on the span of measured generators with the specified realizations.

Let \(J\) and \(W_u\) be linear maps from geometric distributions on the
respective Levis to distributions on the ambient groups. The argument
\(\delta\) belongs to `geomIn` for the star Levi neighborhood. Applying
\(J\) to its forward image under `Passage` and evaluating at \(f\) gives
\[
 |U|^{-1}\sum_{u\in U}\omega(i(u))\, W_u(\delta)(\varphi_u),
 \qquad \varphi_u(y)=f(i(u)^{-1}q(y)i(u))
\]
where the test equality is required on the star open set. The use of a
separate row for each representative allows the translated compact subgroup
in the lemma. The hypothesis `HasCuts` on the target Levi permits testing
its distributions on the indicated neighborhood.

`weightedGenerators` consists of star distributions given on local tests
by a measured orbit times a scalar. A corresponding target Levi generator
is given on local tests by the projected orbit with the same scalar and
`OrbitTransport` for its measures. Its stabilizing subgroup contains the
central factor. The rows must be realized on these two generators, with
that scalar, in one of the following ways.

* `EquiValues` uses the two `equisingularJ` formulas with the neutral
  centralizer and quotient comparisons, discriminants and Iwasawa factors
  of `CoverEquiLaws`.
* `LimitValues` uses the two `modifiedValue` formulas with the moving
  points, convergence, measures, height and root comparisons of
  `CoverLimitLaws`. This is the case used for unipotent generators.

Both realizations identify the subgroup used for the projected measured
orbit with the appropriate neutral Levi centralizer. `ArthurTermsStatement`
is an input to the limit argument. Membership in the span of these
realized generators is a hypothesis. The result does not assert existence
of the realizations for every cover or distribution.
