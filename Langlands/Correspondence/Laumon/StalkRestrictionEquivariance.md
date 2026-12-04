# Equivariance of a stalk restriction defined by a counit

Given a map of schemes \(c:X\to Y\) and morphisms \(x,x':P\to X\) over \(t:P\to Y\),
`derivedStalkRestriction` is the pullback composition isomorphism followed by the
pullback of the counit of \(Lc^*\dashv Rc_*\). It carries \(Lt^*Rc_*B\) to \(Lx^*B\).
An endomorphism of the diagram moving the two points gives a comparison of the two
pullbacks. A map from the pullback of \(B\) to \(B\) then gives the transport between stalks.
These constructions apply to derived complexes of sheaves of condensed modules.

The counit identity for the base-change map, together with the pasting law of the
pullback composition comparison, proves `derivedStalkRestriction_transport`.
Naturality of the pullback square comparison shows that precomposing the restrictions
by an equivariant comparison into \(Rc_* B\) preserves their equivariance.

Over a point \(P=\operatorname{Spec}(F)\), adjunction along \(P\to\operatorname{Spec}(\mathbb Z)\)
induces the transport on the coefficient complex. Naturality of the adjunction
bijection and of the counit transports a commuting square to this coefficient complex.
`pointStalkTransport_eq_pointCoefficientTransport` identifies this description with the
arithmetic stalk transport by using the composition comparisons for the square of points.
