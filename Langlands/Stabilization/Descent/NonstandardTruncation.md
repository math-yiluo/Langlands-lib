# Dilation of the unipotent term in the truncated kernel

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.7 (5), pp. 701–702, compare two global tests by passing
to the Lie form of each parabolic kernel. `NonstandardTruncationStatement`
gives the passage from such Lie expressions to equality of the
unipotent terms in the ordinary geometric trace formula.

Fix a number field \(F\), a finite set of places \(V\) and
\(q\in\mathbf Q^\times\) a unit at all finite places outside \(V\).
The convention in `Parabolic.pull` is \(\phi(X)\mapsto\phi(q^{-1}X)\),
so \(q^{-1}\) corresponds to the scalar acting on the argument in (5).
Take a pinned group with ordinary truncation data \(D\), local pins at
\(V\), two adelic tests \(f,g\) on the group and a function \(\phi\) on
the product of the local Lie algebras.

`Parabolic.row` evaluates the geometric kernel with the identity twist
and trivial character on the diagonal, restricted to the rational
coarse class of \(1\). It includes the split centre average of
`TraceFormula.GeometricKernel.Adelic.kernel`. `Parabolic.Unfolds` requires
that at each standard parabolic and adelic point these two rows are
represented by the Lie expressions of `NonstandardParabolic` for
\(\phi\) and its pullback, respectively. The coordinate maps, level
tests and additive Haar measure must be the same for both rows. They
can depend on the parabolic and adelic point. This hypothesis leaves
the construction of global tests, the unfolding, the exponential
coordinates and the measure comparison to the application.

The conclusion gives equality of the rows and of the functions of the
truncation parameter obtained by integrating the signed diagonal on
the quotient. It also identifies the coarse class with an element of
`GeometricKernel.Classes` and gives equality of its polynomial evaluations
at every parameter, including Arthur's origin, for any `HasExpansion`
of these truncation data. This treats the first term of VI.5.7 (6) on
p. 703. The proper Levi terms require a separate weighted comparison.
