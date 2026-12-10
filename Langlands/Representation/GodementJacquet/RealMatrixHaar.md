# Real determinant density and Haar invariance

`RealMatrixHaarFor` gives left Haar and right invariance for the measure on \(\mathrm{GL}_n(\mathbb R)\) obtained by pulling back additive matrix Haar measure and weighting it by \(|\det|^{-n}\).

Left multiplication on all real square matrices scales additive Haar measure by the inverse of \(|\det|^n\). This follows from scalar Haar scaling and the rectangular matrix change of variables. The determinant density compensates for that scaling. For right invariance, the modular character is trivial on scalar matrices because these are central. The generation argument in `GeneralLinearUnimodularity.character_eq_one` makes the character trivial on the whole group.

The multiplicative determinant density is the real form of the matrix measure in Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5.
