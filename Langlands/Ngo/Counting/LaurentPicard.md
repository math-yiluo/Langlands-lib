# Local Picard points in Laurent coordinates

Let \(k\) be a finite field, \(K\) an algebraic closure in the same
universe, \(F=k((X))\), \(L\) the completed maximal unramified extension
of \(F\), and \(E=K((X))\).

`laurentDiscIso` identifies the power series disc over \(K\) with the
spectrum of the valuation ring of \(E\). `LaurentPicardStatement` includes
the commutative triangle with the two generic point maps from
\(\operatorname{Spec}E\).

The statement gives one \(F\)-isomorphism \(e:L\to E\) identifying the
valuation rings. For any lift of geometric Frobenius, its completed action
corresponds via \(e\) to an automorphism acting on each Laurent coefficient
by geometric Frobenius over \(k\). Both actions preserve and reflect
integrality.

`EquivariantPicardTransport` specifies the induced change on classes of
generic points and compatibility with the two quotient actions.
`TransportsNeutralProjection` requires such transport for every integral
model of a commutative group over \(F\). For a smooth model with
geometrically connected fibres and a bounded torus model of the same
generic group, it also requires transport for the neutral model making the
square of neutral projections commute. The statement gives this property
for \(e\) and the indicated actions.

This internal comparison combines the field and Picard quotient changes
of coefficients for Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§8.2. The identification of a Picard quotient with a moduli functor of
twists is a separate assertion.
