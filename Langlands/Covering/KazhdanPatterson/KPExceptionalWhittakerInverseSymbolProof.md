# Whittaker dimensions under inversion of the symbol

The theorem `Langlands.KazhdanPatterson.kpExceptionalWhittakerInverseSymbol` proves
`KPExceptionalWhittakerInverseSymbolStatement` at every field universe. It transfers the
nonvanishing and dimension-one conclusions of Kazhdan–Patterson Corollary II.2.6 from the
cover defined with `(ψ⁻¹, H⁻¹)` to the cover defined with `(ψ, H)`, for the same twisting
parameter `c` and the two supplied torus formulas.

## Proof

Take `e = RingEquiv.refl F` and `μ = MulEquiv.inv (rootsOfUnity n F)`. The map on the
Steinberg kernel induced by `e` is the identity by `SteinbergGroup.map_id`. Applying `μ`
to the pointwise inverse of `ψ` recovers `ψ`. The same identity for the pairing `H`
holds since the map on field units induced by `e` is the identity. These two equalities
supply the hypotheses of `steinbergKPCocycleRingEquiv`, giving an isomorphism from the
inverse-symbol cover to the cover with symbol `H`. Its projection is the identity on the
linear group, and its restriction to the coefficients is `μ`.

The theorem `kpExceptionalWhittakerExistenceAtCover_ringEquiv` uses this isomorphism and
the given diagonal formulas to transport the conclusion. It pulls back the local splitting,
the genuine inducing data with coefficient character composed with `μ`, and the standard
intertwiner and its integration measure. The resulting correspondence identifies the ranks
of the Whittaker spaces on the intertwiner images. The comparison uses the same orbit count
`kpFreeDotOrbitImageCount (r + 1) n c` on both sides, so it preserves each of the two conclusions.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.2, Corollary II.2.6, printed p. 127 (PDF p. 94). Literature ID
`kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
The corollary supplies the two dimension conclusions. The transport follows from the
Library's cover and representation comparisons. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
