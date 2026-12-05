# The inverse transfer from the small two-place comparison and elliptic orthogonality

The arithmetic globalization proof and the change of local model lift `DivisionTwoPlaceIdentityStatement` in universe zero to arbitrary field and carrier universes. Division-side elliptic orthogonality gives the norm of the elliptic expansion at the two places. It also identifies the nonzero constant at the auxiliary place with the Steinberg sign by the normalized compact quotient pairing.

The three premises are the two-place identity in small universes, elliptic orthogonality at the requested field and representation universes, and elliptic orthogonality in universe zero for the auxiliary place. The remaining inputs are the explicit arithmetic globalization and Steinberg proofs, and the proofs of the regular correspondence and division-unit finite-dimensionality. Applying the reduction yields `UnitaryDivisionTransferExistenceStatement` with its three universe parameters free.

`unitaryDivisionTransferExistence_of_smallInputs` applies the norm and sign
arguments with all fields and carriers in `Type`, and then transports the resulting
Jacquet–Langlands pair. Its two premises are the two-place identity and division
elliptic orthogonality, both in universe zero. The transport preserves the defining
character identity and essential square integrability over the original field, and
realizes the split representation in the requested universe.
