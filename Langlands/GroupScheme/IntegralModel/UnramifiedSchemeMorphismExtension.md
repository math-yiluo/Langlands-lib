# Extension of scheme morphisms from maximal-unramified integral points

`IntegralModel.exists_schemeHom_of_unramifiedIntegralPoints` extends a morphism between the
underlying schemes of the generic fibres of two affine flat integral models over the integers
of a nonarchimedean local field. The source model is smooth, and the morphism sends its integral
points over the maximal unramified extension into the target's integral points. The resulting
morphism has the prescribed generic fibre under the two model identifications.

The proof uses the coordinate argument of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Corollary 2.10.10, as implemented in `exists_schemeHom_of_integralPoints`. It applies
that argument over the Henselian discrete valuation ring of the maximal unramified extension,
whose residue field is algebraically closed. The prescribed generic morphism gives a common
factorization for the two restrictions of the resulting morphism to the double overlap.
`GenericCoefficientDescent.relation_eq_of_generic_factor` extends this equality to the entire
overlap by schematic density. The fpqc projection from the extended source model is an
effective epimorphism, so the scheme map descends to the original model. The same factorization
checks the generic fibre of the descended map after the faithfully flat extension of fraction
fields.

This is the scheme-morphism form of the coordinate extension and descent arguments used for
group homomorphisms in Corollary 2.10.10 and Remark 2.10.19. It applies to maps such as the
conjugation of one group model by another.
