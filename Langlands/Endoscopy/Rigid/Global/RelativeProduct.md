# Relative transfer and the adelic product

The proof of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, Proposition 4.4.1 passes from a normalized rational pair to the product on other pairs using Langlands–Shelstad, Corollary 6.4.B. Here the classical inputs are `PairData` and `RelativeData` for a rational endoscopic element and an adelic element on the inner form. The reference is the second pair.

`PairingInput.term` multiplies a quasi-split evaluation by the inverse rigid pairing. `RelativeEvaluation` asks for the cohomological comparison `RelativePairing` on the classical relative torus and a common local scalar $\epsilon$ multiplying the two four-term expressions. Write $A,B$ for the pairing values, $a,b$ for the four-term expressions and $z$ for the local relative Tate value. Then $B=A z$ by `RelativePairing.value_eq`. Thus `term_eq` gives
$$
  (\epsilon a)A^{-1}=(\epsilon b)B^{-1}\,(a/b)z
$$
when $b\ne 0$. For a realization satisfying adelic torus naturality, `part_ne_zero` proves nonvanishing from the classical product of the four terms. A zero term would force the finite product to vanish. `term_congr` then gives equality at the first pair when two such comparisons for the same classical data have equal reference terms.

`relative_product` assumes adelic torus naturality, a realization, and such local comparisons with a reference family of finite product one. The displayed identity identifies the first family with the reference family times the relative factors. The relative part of `globalProduct` computes the product of the latter as the ratio of the two classical single-pair values. `adelicIndependence` identifies this ratio with `TransferFactor.Global.deltaA` for the specified rational reference. This proves finite multiplicative support as well as the value of the product. Existence of the presentations and normalization of the reference are separate inputs to this argument.

Off the image locus, `product_of_not_image` applies when the local family has finite multiplicative support and at least one zero. It uses the zero convention for `deltaA` and the vanishing of the finite product.
