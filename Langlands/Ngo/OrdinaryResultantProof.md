# Finite order and independence of the equation of the resultant

`Langlands.Ngo.ordinaryResultant` proves `OrdinaryResultantStatement`, the calculation for Ngô §§1.10.3 and 1.11.3 on the geometric disc of an `OrdinaryPair`.

1. `ToralTwist.discDiscriminant_eq` uses the chart equation for the discriminant morphism. Pulling the coordinate back along the composite amounts to evaluating the polynomial variable at the full root product and applying the disc parameter.
2. `Cameral.IsFramedTransfer.disc_factorization` applies `toralTransferFinite` to the common lattices. The invariant given by its product identity is `endoscopicResultant`, since they have the same underlying polynomial. The coordinate equation `discParam_transfer` then gives the signed square identity on the disc.
3. The integral disc coordinate embeds the valuation ring into the Laurent series field. Extend it by `IsFractionRing.lift`. The generic parameter equation identifies the generic ambient image after this map with the pullback of the given regular image. `generic_extension` preserves its regularity upon extending the residue field to the algebraic closure. Hence `discParam_regular` makes the ambient discriminant nonzero.
4. `signed_square_order` excludes zero for each factor. The sign has order zero and the square has order twice that of the complementary product. Nonvanishing permits passage from extended natural orders to natural numbers. Subtraction and division give the claimed exponent.

A frame exists by `EtaleRightTorsor.nonempty_discFrame` over the separably closed residue field. A complementary half exists by `complementaryRoots`. The two discriminants do not involve either choice, so the resulting formula applies to every choice in the ordinary integral comparison.
