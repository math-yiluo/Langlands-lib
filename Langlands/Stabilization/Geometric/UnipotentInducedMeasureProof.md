# From a representing measure to the measured induction matrix

`unipotentInducedMeasure` proves `UnipotentInducedMeasureStatement`.
For each source lift $y$, the data `RadicalMeasure` supply the invariant
sigma-finite measure, its almost-everywhere open intersection property and
its evaluation on constant terms. The argument first treats each component
separately, then uses the resulting support information for a complete
family of target lifts.

## Expansion on one component

Fix $y$ and its target component. The rational element $s^{-1}x$
is unipotent by the Jordan decomposition in the source lift. For a point
satisfying the open intersection condition, `covers_cell` uses
`HasOpenRadicalIntersection.exists_unipotent` to obtain a rational unipotent
in its height conjugacy class. `UnipotentIndices.covers` relates this
unipotent to the chosen representative by conjugacy in the full product of
local groups. The last clause of `heightConjugacy` replaces the conjugator
by an element of the height subgroup with the same action. This gives
coverage almost everywhere. Distinct indices give distinct height classes
since conjugacy in the subgroup implies conjugacy in the ambient group.

The height domain is closed in a locally compact group and inherits second
countability. Apply `orbitalMeasureExpansion` there to the finite family of
representatives. It gives nonnegative weights and detects their nonvanishing
by the mass of the corresponding classes. The ratio hypotheses give
integrability on each centralizer quotient. The finite expansion now yields
integrability for the whole measure and the formula for each test by the
assumed evaluation on constant terms.

## From tests to coordinates

Write $m_y$ for the orbital index of the source lift and $q_y$ for its
measure ratio. In `coordinates_of_expansion`, let $p$ be the unique
unipotent part in the target. By semisimple support, any part on which
`I.indΓ` of $m_y$ is nonzero must be unipotent. Thus `finsum_eq_single`
reduces the evaluation of induction to the single part $p$. Choosing a
constant term for each test $f$ and applying the source ratio identity
identifies the measured sum above with the value at $f$ of
$q_y\,\mathrm{ind}_\Gamma(m_y,p)$.

Every unipotent index $e$ has the form $(p,i)$ by the same uniqueness.
The first equivalence of `unipotentMeasureCoordinates` turns equality on
all tests into equality of the $i$-th basis coordinates. Linearity of the
coordinate map gives

$$
q_y\,\mathrm{res}_\Gamma(e,m_y)
 = \sum_b c_{yb}\,(R_y.\mathrm{lifts}).\mathrm{coord}(e,b).
$$

Here $R_y$ supplies the measured representatives in this one component.

## Support and the full matrix

A nonzero restriction coefficient still gives a nonzero value after
multiplication by the source ratio. Hence some summand has both a nonzero
weight and the required orbital index. `open_orbital` restricts the measure
to that measurable class of nonzero mass and selects a point there satisfying
the almost-everywhere condition. Its conjugacy class lies in the orbital
class modulo the center by using the identity central translate. Monotonicity
of interior preserves the open intersection.

For levels hyperspecial outside the chosen places, `unipotentRadicalSupport`
applies to this support conclusion and the semisimple support hypothesis.
For any finite family $P$ indexed bijectively by the rational unipotent
labels as in the statement, let $e_x$ and $p_x$ be its orbital indices and
measure ratios. The theorem gives both directions of the matrix criterion.
The measured constant-term identities hold on every test exactly when

$$
b_{yx}=q_y\,\mathrm{res}_\Gamma(e_x,m_y)/p_x.
$$

Division by the nonzero target ratio converts the basis coefficient into
the coefficient of the measured target orbital integral.
