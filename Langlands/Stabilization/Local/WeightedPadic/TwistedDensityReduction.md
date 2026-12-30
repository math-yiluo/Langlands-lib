# Twisted density by localization and orbital values

`twistedDensity_of_finiteFibers` proves `TwistedDensityStatement` under two
hypotheses. They separate the geometry of rational orbits from the behavior
of the orbital integral at a singular point. Both hypotheses remain inputs.

## The two hypotheses

Let \(F\) be a characteristic-zero nonarchimedean local field in `Type` and
\(M\) a `SourceSpace` over \(F\). Write \(G=M.G(F)\), \(\theta=M.α(F)\) and
\(B(g,x)=g^{-1}x\theta(g)\). Write \(Z_x\) for the stabilizer of \(x\) in
\(G\) under this twisted conjugation.

* `TwistedFiniteFibersStatement` asks for a Hausdorff zero-dimensional space
  \(Y\) in `Type` and a continuous invariant map \(q:G\to Y\) such that each
  fiber is covered by finitely many rational twisted orbits. The covering
  representatives may depend on the fiber. This is the part of the geometry
  needed by `OrbitalSpace.finite`. For instance, given the Jordan parameters
  and representatives of `Twisted.Coordinates`, the finite cover follows
  by `GeometricTransfer.JordanParameter.finiteOrbits` applied to the
  semisimple fiber. No choice of height coordinates is required here.
* `TwistedSingularOrbitalStatement` assumes `AdmissibleCharacter M`, so
  \(\omega\) is unitary and trivial on the \(\theta\)-fixed centre. It
  concerns \(x\) with no `RegularModel` and with \(Z_x\subseteq\ker\omega\).
  For each such \(x\) it asks for a subgroup \(H\le Z_x\) and an
  `OrbitMeasure` compatible with `M.D.dg`. In particular \(H\) is closed
  and carries a two-sided Haar measure. On \(H\backslash G\) with the
  resulting measure \(\nu\), the function
  \[
        Hg \longmapsto \omega(g) f(B(g,x))
  \]
  must be integrable for every compact locally constant test \(f\). Its
  integral must vanish if \(f\in M.\mathrm{tests}.\mathrm{kernel}\), the
  joint kernel of the normalized regular forms using the neutral measures.
  The same \(H\) and measures must work for all tests at \(x\). Taking
  \(H=Z_x\) is allowed. The weaker subgroup condition suffices because the
  argument uses a positive measure on a space mapping onto the orbit.

The second hypothesis isolates the singular vanishing needed in the
nonarchimedean case of Waldspurger §5.5, Remark (1). That remark invokes
Shalika germs and descent. The explicit measure, convergence and subgroup
formulation here is an internal sufficient condition. It uses the unscaled
integral, since only its vanishing matters. The conclusion is the regular
version of the distribution assertion of Remark (2) formulated in
`TwistedDensity`. The finite-fiber hypothesis is an internal means of
proving this implication.

## Localization on one test

`Distribution.eq_zero_of_fiberwise` works with a continuous map \(q:X\to Y\)
from a Hausdorff space to a Hausdorff zero-dimensional space, invariant
under homeomorphisms \(a_i\). Fix a test \(f\) and scalars \(\chi_i\).
Suppose every algebraic distribution with \((a_i)_*S=\chi_iS\) supported
on a single fiber kills \(f\). Then every distribution \(T\) with this
covariance kills \(f\).

The proof adapts the algebraic separation argument of `LocalizationProof`.
Use `multiplyTest` to cut tests by clopen sets pulled back from \(Y\).
For each \(y\), take the subspace of tests \(g\) for which some clopen
neighborhood \(U\) of \(y\) satisfies
\[
  T(1_{q^{-1}(V)}g)=0 \qquad\text{for all clopen }V\subseteq U.
\]
Intersections give closure under addition. If \(f\) lies outside this
subspace, an algebraic linear form \(S\) kills the subspace and detects
\(f\). Every test vanishing on the fiber belongs to the subspace because
the image of its compact support is closed and misses \(y\). Moreover
\(g\circ a_i-\chi_i g\) belongs to the subspace since invariant cutoffs
commute with pullback. Thus \(S\) has the required support and covariance,
a contradiction. The resulting neighborhoods for \(f\) cover the compact
image of its support. For a finite subcover, induction adds each clopen set
with the earlier union removed. The cutoff by the whole union equals \(f\).

## Finite orbits and the rational chart

`OrbitalSpace.eq_zero_of_hasValues` assumes a unitary character and
`HasValues` with the full set of quotient distributions on every fiber.
For a test in the quotient kernel, `valueCoverage` supplies a generator
for each orbit required by `Distribution.characterSpanning`. Each generator
is a quotient functional composed with the test map, hence kills the test.
Apply the spanning theorem to the subspace of distributions that kill the
test. The fiber is closed, invariant and has finitely many orbits. This
proves the single-fiber hypothesis of localization.

In the rational chart the left action is \(g\cdot x=B(g^{-1},x)\), so
pullback uses \(x\mapsto gx\theta(g)^{-1}\). The construction follows
`TwistedDimensionProof`, using its smoothness and normalized pullback
lemmas. The invariant parameter supplies the fiber support condition
because every point used by a regular integral has the same parameter as
its base point. The finite covering gives a finite image in the orbit
quotient.

For a relevant point `orbit_value` uses the singular hypothesis outside
the strongly regular locus. At a regular point it uses the given neutral
measure and convergence. The nonzero discriminant permits cancellation
of the normalizing factor. The measure in either case is positive on
nonempty open sets by `IsCompatible.isOpenPosMeasure`. For the orbital
value with scale one, the chosen coset representative gives precisely
\(f(B(g,x))\omega(g)\) because the inverse in the left action cancels the
inverse used by `OrbitMeasure.integrand`. Triviality of the character on
\(H\) makes this the descended function. This proves `HasValues`. Finally
`TraceCriterion.normalized_zero_iff` converts the full regular vanishing
assumption to membership in the neutral test kernel, as needed above.

## Source

J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.5 p. 36, §§4.1–4.2 p. 103 and §5.5 Remarks (1)–(2) p. 126.
Source ID `waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`.
