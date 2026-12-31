# The corrected product at the reference pair

The proof of Proposition 4.4.1 in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), separates a quasi-split factor from two rigid pairings. This module proves the resulting product comparison at the reference pair.

Let $z_v$ denote a complex value at each place. With the reference data of `ReferenceFactor`, `referenceValue` is the value in `RefinedFamily.isRigidFactorValue` when $z_v$ is the evaluation of the quasi-split input. `correctedReferenceValue` multiplies that expression by the specified simply connected correction. Thus it is

$$
\langle z_{\mathrm{sc},v},\dot y'_v\rangle\,
z_v\,\langle c_v,s_v\rangle^{-1},
$$

where $c_v$ is the projected reference class and $s_v$ the matched point. `correctedReferenceValue_congr` shows that changing the local adjustment and its factorization has no effect, with the common lift and the value $z_v$ fixed.

Assume that the chosen places cover the finite quotients as in `CoversQuotients`, and that a torus family for the extension satisfies `TorusFamily.Localizes`. If $z_v=1$ almost everywhere, `correctedReferenceValue_product` gives the same property for the corrected values and identifies their product with $\prod_v z_v$. In particular, normalization of the quasi-split reference product to one suffices for normalization of the corrected reference product to one.

The proof regroups the two pairings into `ReferenceLift.pairingTerm`. Its support is finite and its product is one by `matchedPairing_product`. The map from complex units to complex numbers preserves this finite product. Taking the union of the two supports now suffices to multiply the products, even if a quasi-split value is zero. The comparison leaves the quasi-split normalization and the passage to general adelic pairs separate.
