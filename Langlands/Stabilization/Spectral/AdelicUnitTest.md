# Tests with the unit outside a finite set of places

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.4, printed pp. 1212–1213, enlarge the set of places so that tests with
the unit at the omitted places separate a finite collection of characters.
`AdelicUnitTestStatement` is the underlying exhaustion and finite-dimensional
detection statement for the full adelic test space in `AdelicCharacter`.

Write \(L_p\) for the specified compact opens at finite places. Every adelic
point is required to have component in \(L_p\) at almost all finite places.
The subgroup `CanonicalSelectedTrace.outside L ∅` of points trivial at
infinity and lying in \(L_p\) at every finite place is assumed compact.
All infinite places are understood to be displayed. The finite set \(V\)
records the additional displayed places.

In the group coordinate \(g\mapsto g\delta\), `IsUnitOff L V h` says
\[
  h(g) = f_V(g_\infty,(g_p)_{p\in V})
    \mathbf 1_{\{g_p\in L_p\ \forall p\notin V\}}.
\]
This is the omitted-factor convention of `TraceFormula.restrictedAdelicTest`.
The indicator has value one on the subgroup, with no volume scalar. It is
the convolution unit of the spherical algebra when the local compact open
has volume one. Where the rational origin represents the chosen twisted
compact coset, translation gives the corresponding twisted indicator.
The definition allows joint dependence on displayed coordinates. It imposes
regularity on the full test through membership in `AdelicTwist.Test`, with
no assertion about decomposition of \(f_V\) into simple tensors.

The first conclusion says that each test has this form at every sufficiently
large \(V\). The second says that for a finite-dimensional space \(E\) of
complex-valued functions on the test space, restriction to these tests is
injective at every sufficiently large \(V\), with one threshold for all
members of \(E\). In particular one can take the span of a finite collection
of twisted characters. Both thresholds may be enlarged to include a
prescribed ramification set.
