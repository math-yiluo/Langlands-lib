# Coordinate comparison of covers with matching coroot symbols

`Langlands.CentralTwoCocycle.reverseComparison` inverts a comparison of two
central cocycles over the identity maps, and `twistComparison` multiplies the
source and target of a comparison by cocycles that agree along the base map.

`coordinatePushoutComparisonOfSymbols` compares the Steinberg pushout covers
of `SL_{r+1}(F)` and `SL_{s+1}(F)`, for positive `r`, along the coordinate
inclusion `slCoordinateEmbedding f`. Its setting is a field `F`, a commutative
coefficient group `A`, and a common natural number `n` whose image in `F` is
nonzero (`hn : (n : F) ≠ 0`) and which annihilates the coefficients
(`hA : ∀ a : A, a ^ n = 1`). At the two ranks, `hc` and `hc'` say that the
kernels of the Steinberg projections are central, and `ρ` and `ρ'` are
homomorphisms from these kernels to `A`; they define the two pushout covers.
Given these data, the hypothesis of the comparison is that the coefficient of
each Steinberg torus defect `typeASteinbergDefect α x y` in the smaller cover
equals that of the defect of the image root `typeARootCoordinate f α` in the
larger cover. Pull the larger cover back along the coordinate inclusion. The
smaller Steinberg group maps into both this pullback and the smaller pushout.
On a coroot defect the coefficient in the pullback is the coefficient of the
corresponding defect in the larger pushout, so by hypothesis the ratio cover
`comparisonRatio` has trivial coroot defects. By
`exists_splitSLOfTrivialDefects`, which again uses the exponent `n`, its
nonzero image in `F` and the annihilation of `A`, it has a homomorphic section, and the
coefficient of that section supplies the comparison cochain
(`comparisonMapDataOfRatioSection`).

`kpCoordinateComparisonOfSymbols` gives the corresponding comparison of the
normalized Kazhdan–Patterson cocycles `steinbergKPCocycle` of `GL_r(F)` and
`GL_s(F)`, with the same bilinear form `H : Fˣ →* Fˣ →* A` and determinant
parameter `c` on both, along the interval inclusion `glCoordinateEmbedding
(intervalCoordinateEmbedding a ha)` with `a + r ≤ s`. It works in the same
setting: positive `r`, the common exponent `n` with `(n : F) ≠ 0` and
`a ^ n = 1` on `A`, and the central-kernel data `hc`, `hc'` with coefficient
homomorphisms `ρ`, `ρ'` at ranks `r` and `s`. Its hypothesis is the matching
of torus-defect coefficients along the coordinate embedding
`determinantCoordinateEmbedding (intervalCoordinateEmbedding a ha)`. The determinant embeddings commute with
the coordinate inclusions once the determinant coordinate is sent to the last
position (`determinantEmbedding_glCoordinateEmbedding`). They pull the
special-linear comparison back, the common determinant twist preserves it,
and the normalized Bruhat cochains `steinbergKPCocycleMapData` carry it to the
normalized Kazhdan–Patterson cocycles.
