# Translated archimedean Jacquet integrals

Let $K$ be a totally complex number field. `IsKPComplexWhittakerScale ψ b` means that at each infinite place $v$, under the specified identification with $\mathbb C$, the restriction of $x\mapsto\psi(-x)$ is `complexScaledCharacter (b v)`, where $b_v$ is nonzero. This convention absorbs the sign from the Whittaker coefficient. For a continuous nontrivial adelic character trivial on $K$, the local component supplied by `globalInfiniteAdditiveComponent` is nontrivial. Transport by the negative inverse of the identification preserves this property, so the classification `exists_complexScaledCharacter` supplies the scales.

`kpScaledIntegrand` multiplies the scaled character of the sum of the adjacent upper entries by $f(w_0^{-1}nt)$, for an arbitrary evaluation point $t$. `kpScaledIntegral` uses the product of the standard complex measures on the inversion coordinates. In positive rank the change of variables `revUnipotent` identifies this integral with `openCellIntegral` with the same scale, entry measures and evaluation point. For a compact-finite flat family the restriction to the unitary group is independent of the parameter. Applying `canonicalJacquetFamily_properties` to that profile gives an entire function of the parameter agreeing with the integral on the dominant region. This uses compact finiteness of the original family and allows arbitrary $t$.

`kpTranslatedArchFactor` is the product of the archimedean section values on the Weyl and unipotent coordinates translated by a tuple $t$, multiplied by the height character of their translated lift and the adelic phase. `kpPlaceSetSplitIntegral_kpTranslatedArchFactor` uses a family lifting the inverse rational long Weyl element and complex group splittings projecting to the identity maps. At base parameters $s_v$ and shift $\nu$, the split integral against the indicator of integrality at every finite place is

$$
c_K^{-|W|}\prod_v \operatorname{kpScaledIntegral}(b_v,t_v,F_v(s_v+\nu)),
$$

where $W$ indexes the inversion coordinates and $c_K$ is `kpSelectedPlaceCovolume K`. As in `KPComplexArchimedeanSplitIntegral`, the proof expands the phase using the archimedean idempotent and applies the flat-family height identity, here to the translated tuple. The selected-place product measure with empty finite set gives the covolume factor. Transposing the product coordinates and reindexing inversions yields the local integrals. The identity uses Lean's total integral and makes no convergence assertion outside the chamber.
