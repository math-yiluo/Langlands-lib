# Closed-fibre coefficient purity from local abelian models

`CMHarrisFixedPointLocalGoodReductionStatement` asks for a compatible good abelian model at the framed generic point of each Frobenius-fixed lift. The model may be over a finite extension of the completion. The condition concerns the abelian variety used for the coefficient calculation in Kottwitz, *Points on some Shimura varieties over finite fields*, §16.

`cmHarrisCoefficientPointwisePurity_of_localGoodReduction` gives the closed-fibre purity implication. At places with the coefficient residue characteristic, the fibre coefficients vanish. At every other place the prime is a unit in the place localization. The good model then yields the Weil eigenvalues of the generic operator, and the closed-to-generic stalk comparison carries the same eigenvalues to the closed fibre.
