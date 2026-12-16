# Geometric fixed points in a smooth proper family

`Langlands.AlgebraicGeometry.TameFixedLocusStatement` isolates a
fixed-point argument for Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §5.4.2 and Proposition 5.4.3 (published edition, pp. 95–96).
In the description by components, membership in the inertia generating
set requires a geometric fixed point on the component selected by the
mark. Knowing the permutation of components detects stabilization of
that component and leaves the fixed-point condition to check.

Let \(Y\to S\) be smooth and proper. Suppose an automorphism \(\sigma\)
over \(S\) satisfies \(\sigma^n=1\) for a positive integer \(n\)
invertible in the global functions on \(S\). The statement asserts that
the scheme equalizing \(\sigma\) and the identity over \(S\) is smooth
and proper over \(S\). Its image is open and closed. A geometric point
of \(S\) lies in that image exactly when it has a lift to \(Y\) over
the same algebraically closed field which is fixed as a morphism.

The proposed argument uses the infinitesimal lifting criterion.
Near a fixed point, lifts through a square-zero extension, when
nonempty, form a torsor under a module of derivations. Averaging the
differences of the translates of a lift gives a fixed lift because
\(n\) is invertible. The equalizer is closed by separatedness and
locally of finite presentation by the diagonal of the smooth family.
Properness then follows from properness of the family. Smoothness
and properness give an open and closed image, and a nonempty fibre
of finite type over an algebraically closed field has a rational point.
The smoothness hypothesis is important when applying this argument to
normalizations in families.
