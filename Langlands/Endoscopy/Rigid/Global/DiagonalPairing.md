# Pairing local rigid classes with the diagonal

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §§3.8 and 4.1, interprets the localization obstruction by duality. The local normalization here is `Rigid.reductivePairing` with `localReductiveFamily`, evaluated on the image of the local rigid class in the quotient by simply connected twists. Thus `placePairing` evaluates the dual character directly on the inverse Tate–Nakayama coordinate. The pairing uses the character itself, with no inversion.

`placePairing_trivial` uses the zero coordinate of the basepoint. Multiplication and inversion in the second variable follow by evaluation, and `placePairing_sameComponent` uses torsion of the local norm coordinates. On a restricted family the support is finite for any choice of local dual elements, since the pairing is one off the support of the original classes.

`placePairing_product` applies diagonal duality on the direct sum to the inverse local coordinates, giving the value of a global plus character on the pointed obstruction. Consequently all these products equal one if and only if the obstruction vanishes. The reverse implication uses separation by complex characters on the global augmentation quotient. For a global duality family compatible with localization, `ReductiveFamily.Localizes.pairing_product` deduces product one on the localizations of a single global class.

`pairing_products_iff_global` combines the equivalence with `PointedImageStatement` as a hypothesis. In this form orthogonality to the full diagonal characterizes simultaneous realization of the original local pointed classes, including the real places.
