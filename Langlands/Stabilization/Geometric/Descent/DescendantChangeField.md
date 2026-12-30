# Changing fields and conjugating the descendant

`CentralQuotient.extendField` uses the base change of an fppf quotient and the field extension theorem for connected reductive groups. For the induced kernel, choose a separable polynomial whose splitting field is a given Galois splitting field. The splitting field of its image over the extension receives both fields, so `IsInducedTorus.baseChange_of_common_splitting` applies.

`semisimple_rationalExtend` takes one closed matrix embedding over the original field. Its matrix on the specified point remains semisimple after extending coefficients to the new field and then to its algebraic closure. Over that algebraically closed field, `semisimple_of_closed_matrix` detects semisimplicity in every representation. The matrix criterion reflects semisimplicity back to the new field for each representation there.

`descendant_extend_conj` uses `centralizerIso_fac` for full centralizers and `IdentityComponent.baseChangeIso` to transport the neutral inclusion. Taking the inverse image under the quotient commutes with base change. The two inner automorphisms, by the conjugating point and by its image, commute with the quotient homomorphism. This identifies the transported inverse image on all test schemes.
