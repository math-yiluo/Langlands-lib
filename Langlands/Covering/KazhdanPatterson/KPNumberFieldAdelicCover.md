# The adelic Kazhdan–Patterson construction on number field completions

Let \(K\) be a number field containing a primitive \(n\)-th root of
unity. The index set consists of the finite and infinite places of
\(K\). The completion at each finite place uses the absolute value of
that place, and the completion at each infinite place uses the
archimedean absolute value. `kpNumberFieldAdeleDiagonal` maps a scalar
to its images in these completions. At every finite place where a
nonzero scalar has absolute value one, its image lies in the local
valuation subring. These places are cofinite, so the diagonal belongs
to the restricted product. The full completion is used at each
infinite place.

The local pairings in `kpNumberFieldPlacePairing` use the arithmetic
Steinberg symbols on the completions, valued in the one group
\(\mu_n(K)\). The real-place pairing is the sign pairing when
\(n=2\). The complex-place pairing is trivial. On pairs of rational
units the product over all places is one by
`KTheory.finprod_placeSteinbergSymbol`. The degree is a unit at
almost every finite place. At those places the tame formula makes the
pairing trivial on pairs of integral units.

`kpNumberFieldAdelicCocycleData` uses the full integral general linear
level at those tame places and the identity level at the remaining
places. It takes centrality and coefficient maps of the local
special-linear Steinberg kernels, and homomorphic lifts of the local
special-linear levels. The restricted-product cocycle pulls back
those pushouts through the determinant embeddings. Its determinant
correction has exponent \(c+1\), and the coboundaries of the chosen
lifts normalize the cocycles on the levels. Integral levels at
almost all places suffice for the restricted-product group.

`kpNumberFieldAdelicRationalLift` takes the inverse Hilbert-symbol
identities on the local torus defects and injectivity of the rational
torus-quotient projection. Under these hypotheses, reciprocity kills
the rational torus defects and the resulting homomorphism projects
to the rational general linear diagonal. For the Kazhdan–Patterson
cover, the local data are those of the arithmetic special-linear
pushouts with their integral lifts at the tame places.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), §0.1, pp. 41–44 (PDF pp. 8–11), for the determinant
  correction and integral levels, and §0.2, pp. 49–51 (PDF pp. 16–18),
  for the restricted-product cover and rational lift.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
  Publ. Math. IHÉS 35 (1968), §7, p. 34 (PDF p. 30), for the product
  of local symbols valued in the global roots of unity.
  [DOI 10.1007/BF02698923](https://doi.org/10.1007/BF02698923)
