# Contravariant action of the local endomorphism algebra

`virtualCrystalAction` first takes the map on rational p-divisible groups
and then applies `DieudonneRealization.rationalMap`. Its identity and
composition rules give a ring map into the opposite endomorphism ring.
Extending scalars through `AlgHom.liftEquiv` and moving the opposite to
the source gives the required algebra map.

Transport along the scalar extension of `CategoryTheory.End.linearEquiv`
lets `virtualCrystalInjection` apply. Its prescribed values on integral
morphisms follow from `rationalPDivisibleGroupFunctor_map_homToHom0` and
`rationalMap_ofHom`. Finally, tensor induction reduces commutation with
Frobenius to `rationalMap_intertwines` and the fact that Witt Frobenius
fixes the embedded p-adic field.
