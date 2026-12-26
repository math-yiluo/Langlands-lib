# Proof of continuity of translated orbital integrals

`Langlands.Stabilization.Ordinary.Local.orbitalShiftContinuity` proves
`Langlands.Stabilization.Ordinary.Local.OrbitalShiftContinuityStatement`
(module `Langlands.Stabilization.Ordinary.Local.OrbitalShiftContinuity`).
It combines `localTestRegularity`, `localTestNonvanishing` and
`orbitalTranslateBound`, the last applied to local data with a single
component.

Fix measures for which the orbital integrals converge
(`LocalTestData.Measures.Converges`), a component $i$, a strongly regular
point $a$ and a test $f$. The claim, `ShiftContinuous`, is continuity at
$z=1$ of `shiftedIntegral`, the integral over the fixed quotient of the
point group by the centralizer of $a$, for the fixed quotient measure, of
$[x]\mapsto f_i(z\,x^{-1}ax)$.

## A component on which the test vanishes

If $f_i$ vanishes at every point, then for every $z$ the integrands at $z$
and at $1$ agree at each quotient representative, both being $0$. The
translated integral is therefore constant in $z$, hence continuous.

## A component on which the test is somewhere nonzero

Suppose $f_i(x)\ne0$ for some $x$.

**Data with one component.** The private definition `single` is the
`LocalTestData` with index set `Unit` whose only component is the component
$i$, with the same central group, central embedding, character, compact
subgroup, compactness and maximality. The private definition `measures`
restricts the given measures to this component; its quotient measures are
those of the component $i$.

**Convergence passes to the single component** (private lemma
`converges`). A test $u$ for the single component data is a test on the
component $i$. Extending it by zero on the other components
(`Function.update 0 i`) gives a test for the original data with the same
quotient integrand on the component $i$, which is integrable by the
convergence hypothesis.

**Hypotheses of the translation bound.** For each point $y$ of the
component, `localTestNonvanishing` applied to $f$, $x$ and $y$ gives a test
$g$ with $g_i(y)\ne0$, and its entry $g_i$ is a test for the single
component data that is nonzero at $y$. The first conjunct of
`localTestRegularity`, applied to the single component data, gives
continuity of all its tests.

**Conclusion.** The second conjunct of `orbitalTranslateBound` for the
single component data, with these hypotheses and the convergence above,
applied to the unique index, the point $a$ and the test with entry $f_i$,
is continuity at $1$ of the integral of
$[x]\mapsto f_i(z\,x^{-1}ax)$ over the same quotient for the same measure.
This is the required continuity of `shiftedIntegral`.
