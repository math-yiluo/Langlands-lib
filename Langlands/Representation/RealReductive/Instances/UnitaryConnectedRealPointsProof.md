# Connected real points of the signature unitary group

`unitaryGroupConnectedRealPoints` proves `UnitaryGroupConnectedRealPointsStatement`
for all \(n,p\), with the signature given by `signatureMatrix n p`. The hull is
the unitary subgroup for the signature adjoint involution on a one-factor matrix
product. Its inclusion into the ambient units has range equal to that subgroup.

`exists_pi_signatureUnitary_curve` constructs a continuous curve from the
identity to any point of a product of signature unitary groups. It uses
`Langlands.Shimura.exists_signatureUnitary_curve` in each factor and the
continuous multiplicative equivalence between the units of a product and the
product of the units. The adjoint condition is checked coordinatewise. The image
of each resulting curve is preconnected and contains the identity, so the endpoint
belongs to the hull's identity component in the one-factor case. A polynomial
function that vanishes on that component thus vanishes on the entire hull.

Wallach, *Real Reductive Groups I* (1988), Example 2.1.2 (7), treats
\(U(p,q)\) acting on \(\mathbb C^{p+q}\).
