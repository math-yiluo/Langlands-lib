# Analytic hypotheses for covered elliptic orthogonality

`KPSquareIntegrableEstimatesStatement` asks for two assertions about each
genuine irreducible representation square-integrable modulo the center of the
Kazhdan–Patterson cover, over a characteristic-zero nonarchimedean local field
with the roots of unity and cover data of `KPEllipticOrthogonalityStatement`.

1. Let a locally integrable function represent the character distribution and
   give the character values at all regular semisimple points. If the product
   of its norm and the Weyl discriminant factor is bounded on the regular
   semisimple part of every compact set, the same bound property holds on the
   determinant window, with a constant uniform on that window.
2. Take a two-sided Haar measure whose restriction to the window pushes forward
   to the given central quotient Haar measure. For a vector and a smooth dual
   vector pairing to one, multiply the conjugate coefficient by the formal
   degree for this quotient measure. Its orbital integrals vanish on good
   regular nonelliptic elements for all compatible quotient measures as in
   `HasZeroKPNonellipticOrbits`.

These hypotheses come from the separate requirements of
`integrable_windowCharacterPairing` and `integral_kpEllipticCharacterCutoff_eq_full`.
This module proves the implication to elliptic orthogonality assuming also
`KPCharacterLocalIntegrabilityStatement`. It does not prove either input.

In `kpEllipticCoefficientTrace_of_squareIntegrableEstimates`, choose a full
character for the first representation by local integrability. A finite
subcover gives compact bounds and the first assertion gives the window bound.
The integrable full pairing with a coefficient of the second representation
has integral equal to the equivalence indicator by `integral_kpWindowCharacterPairing`.
The coefficient is anti-genuine since the prescribed roots of unity act by
unit scalars. The second assertion now permits restriction of the pairing to
the elliptic locus without changing its integral. The resulting coefficient
trace identity gives the relations via `kpEllipticOrthogonality_of_coefficientTrace`.
