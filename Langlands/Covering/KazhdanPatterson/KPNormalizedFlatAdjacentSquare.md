# The square of a normalized adjacent intertwiner on the common strip

`WeilHilbertSymbol.kpNormalizedFlatAdjacentSquare` proves
`WeilHilbertSymbol.KPNormalizedFlatAdjacentSquareStatement` for the
Kazhdan–Patterson number field cover of rank \(m+1\), with injective
coefficient character and covolume-one additive Haar measure. Write \(w\)
for the swap of adjacent indices \(i,j\), with \(j=i+1\). For a normalized
intertwining family \(N\) and a flat family \(F\) through a smooth inducing
section of character \(\omega\) and exponent \(l\), the conclusion is
\[
 N(w)(N(w)(F(\nu)))=F(\nu).
\]
We require \(n((l_b+\Re\nu_b)-(l_a+\Re\nu_a))<1\) for all \(a<b\), both
for \((l,\nu)\) and for the pair obtained by applying \(w\) to both entries.

## Derivation

`flatValue_swapSquare_of_compactFinite` reduces the equality to inducing
sections finite under the archimedean compact group. The adjacent indices
force the rank to be at least two. To apply `kpStarCommonStripSquare`,
the proof constructs its auxiliary data as follows.

* The root character and commutator theorems in `KPRootPowerHeckeExistence`
  give systems of reciprocal root characters and completed functions for
  both \(\omega\) and \(w\omega\). Weyl transport preserves the character
  and exponent conditions. Since \(w^2=1\), the second conjugation recovers
  \(\omega\). Thus `kpNormalizedFlatSection_mem_sections` applies in both
  directions throughout the respective source strips.
* `kpAdelicStoneVonNeumann` gives rational extensions. Centrality of the
  power center in the covered torus implies its inclusion in a chosen
  product of local maximal abelian subgroups. The first rational extension
  is continuous and extends to a star character of this product by
  `exists_isKPStarCharacter_of_continuous_rationalExtension`.
* `exists_kpAdelicLocalProduct_weyl` realizes the Weyl conjugate as another
  such product. `IsKPStarCharacter.weyl` and `kpStarWeylCharacter_apply_eq`
  transport the star character and identify its value on each conjugate.
  The two applications of `kpAdelicStoneVonNeumann` then give compactness
  and invariant probability measures for both star quotients.

The common-strip theorem now supplies the required equality on compact-finite
sections through their canonical flat families, completing the reduction.
