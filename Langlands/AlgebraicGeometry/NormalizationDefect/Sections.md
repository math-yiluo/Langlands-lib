# Sections of the normalization quotient over an affine base

Let \(y:Y\to S\) be a reduced curve family with simultaneous normalization
\(\xi:Z\to Y\). The starting point is `normalizationQuotientDirectImage`,
the direct-image result of Ngô, Proposition 5.1.2. The application to the
invariant defect needs the specific map on sections as well as the
existence of an isomorphism.

For a base change \(t:T\to S\), `transport_adjunction` identifies the
adjunct of the quotient comparison with the transport defined by the
projection square. Both maps agree after precomposition with the quotient
projection by the compatibility of the comparison with that projection.
`iso_transport` uses the base change clause of the direct-image theorem
and this identity to obtain an isomorphism on the base.

When \(S=\operatorname{Spec}R\) for a local ring, `finite_free` applies the
finite locally free criteria to the direct image. The affine equivalence
identifies this sheaf with the one associated to its module of sections.
That module is finitely presented and flat, hence finite free over \(R\).

For a ring homomorphism \(R\to K\) to a field, `sections_equiv` composes
`affineScalarSectionsIso` with global sections of the direct-image
comparison. The formula for the image of \(1\otimes x\) follows from the
affine unit formula and `pushforwardBaseChangeOf_adjoint_app_top`. It is
exactly `pull` along the projection square, as needed for equivariance.
