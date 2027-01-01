# Conjugate tests on the common extension

`MeasuredGeneratorTransport` uses two quotient changes of variables to
compare added orbital evaluations. This module constructs the change on
the common target when conjugation relates the two lifted families of
tests. The argument comes from right invariance in
`OrbitalLift.QuotientMeasure` and the formula for `MeasuredClass.point`.

For a representative $x$ of an ordinary class, `MeasuredClass.right`
acts on the left quotient $G_x\backslash G$ by right multiplication by
$t$. Right multiplication by $t^{-1}$ gives the inverse. Both translations
are measurable by the invariance property of the quotient measure, which
also proves measure preservation. The conjugate seen at the translated
coset is

$$
 (at)^{-1}x(at)=t^{-1}(a^{-1}xa)t.
$$

Thus if $f_i(y)=g_i(t^{-1}yt)$ for all $i$ and all $y$ in the component,
`MeasuredClass.matches_of_conjugate` identifies the normalized integrands
using the same translation for the whole family. Applying this on the
component of each measured class yields `Measures.matches_of_conjugate`.

A `TensorChange.Projection` specifies a central extension through which
the extra test map is pullback, with the torus inclusion of
`FiniteTensorPullback`. Its `finite` theorem therefore supplies the
required preservation of finite Hecke tests. For two such projections
and measures on the common presentation, `targetTransport_of_conjugate`
deduces `Common.TargetTransport` from the pointwise conjugacy relation
on projected points. The conjugating element may depend on the component.
The map of generator indices and the pointwise relation are inputs.
