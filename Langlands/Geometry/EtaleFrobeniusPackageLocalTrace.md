# Trace at a contracting open lift

`PackageLocalComparisonStatement` gives the local clause of
`FrobeniusCorrespondencePackageStatement` over an algebraically closed
field of positive characteristic different from $\ell$. The base scheme
is proper. The first leg is a finite geometric torsor. The second leg is
an arbitrary map over the field followed by an endomorphism over the field.
The two coefficient maps are given on a lisse system, together with the
comparison data for its realization.

For every fixed rational point and every lift to an open in the support
where the restricted correspondence is contracting at the lift, the
categorical trace of `contractingStalkMap` is the image of the λ-adic
trace of `localOperator` under the coefficient embedding and the map to
endomorphisms of the tensor unit. The geometric point used here is the
one given by `packageFixedPointsEquiv`.

`restrictedTwistTrace` applies `openTorsorNormalization` to the singleton
fibre square. Then `restrictedStalkMap_eq_ordinaryLocalOperator` identifies
the two operators up to transport along associativity of composition.
`trace_eq_of_iso` removes the transport and `ordinaryLocalOperatorTrace`
computes the resulting trace.

`packageLocalComparison` uses the inverse deck action. The torsor property
gives triviality of the stabilizer by `inverseDeck_free`. The fixed-point
equality and pullback square come from contraction. The proof transports
the categorical trace along `package_restrictSupport_eq_restrictedTwist`
and the λ-adic trace along the equality between the image of the open lift
and the specified fixed point.
