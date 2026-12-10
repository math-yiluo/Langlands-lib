# Local Frobenius for the identity correspondence

For a fixed point of a Frobenius morphism, `pointFrobeniusOperator` acts on the diagram of sections of the pulled back coefficients. It identifies the point with its composite with Frobenius, then applies the coefficient map. The isomorphism `identityLocalSectionsIso` removes inverse image along the identity leg from the diagram used by `localOperator`.

The theorem `localOperator_identity_eq_pointFrobeniusOperator` compares these maps through the isomorphism. The proof uses naturality of the inverse-image comparison and compatibility of composition with equality transport. The base-change theorem for the identity correspondence follows from the general base-change identity, because transporting an identity coefficient map conjugates an identity by an isomorphism.
