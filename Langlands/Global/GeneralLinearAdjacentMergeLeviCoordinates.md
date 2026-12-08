# Matrix coordinates on the Levi part of an adjacent block merge

## Statements

Let `C` be a block shape of `GL_N` (`Langlands.GeneralLinear.BlockShape N`), with block `i` of
size `C.size i` and coordinate `C.index i x`. Its weight `blockShapeWeight C` is `-i` on block `i`.
For `h : j + 1 < C.length` let `D = C.adjacentMerge j h` be the shape in which the blocks `j` and
`j + 1` are merged, and let `m = C.adjacentMergeIndex j h` be the merged block. Write
`b = C.size j` and `a = C.size (j + 1)`.

The subgroup functor
`leviUnipotent (blockShapeWeight C) (blockShapeWeight D)` consists of the matrices of the radical
of `C` that lie in the Levi subgroup of `D`. For a block swap this is `adjacentSwapLevi` of
`GeneralLinearAdjacentSwapLevi`.

- `measurePreserving_normalizedHaarMeasure_of_rational_iff`: let `U` and `V` be subgroup functors
  of affine group schemes of locally finite type over a number field `F`, with closed adelic
  points. Let `a : U(𝔸) ≃ₜ* V(𝔸)` be a topological group isomorphism with `a x ∈ V(F)` exactly
  when `x ∈ U(F)`. Then `a` is measure preserving from `normalizedHaarMeasure F G U` to
  `normalizedHaarMeasure F H V`. Each measure rescales Haar measure by the reciprocal of the
  rational quotient volume in the extended nonnegative reals. For finite positive volume the
  quotient has mass one. For infinite volume the rescaled measure is zero. The Library's
  `measurePreserving_adelicSubgroupIso_normalizedHaarMeasure` is the case of an isomorphism
  induced by an isomorphism of group schemes.

- `adjacentMerge_size_eq C j h : b + a = D.size m`.

- `adjacentMergeCut C j h : Fin (D.size m - 1)` is the position `b - 1` inside the merged block.
  Cutting the merged block after it gives back the blocks `j` and `j + 1` of `C`.

- `oneCutWeight_adjacentMergeCut`: the one-cut weight of this position (`oneCutWeight` of
  `Langlands/Automorphic/BlockShapeSingleCut`) is `twoBlockWeight (adjacentMerge_size_eq C j h)`,
  the weight of the two-block radical `[[1, X], [0, 1]]` with `X` of size `b × a`.

- `adjacentMergeCut_lt_index_iff`: the global cut `blockShapeSingleCut D m (adjacentMergeCut C j h)`
  lies before the coordinate `C.index i y` exactly when `j < i`.

- `blockShapeWeight_eq_standardBlockWeight_insert`: `blockShapeWeight C` is the standard weight
  `standardBlockWeight` of the cuts of `D` together with this cut.

- `integral_eq_rectangle_of_eq_twoBlock hd V hV f`: for a closed subgroup functor `V` of `GL_d`
  equal to the two-block radical `GeneralLinearBlockUnipotent.subgroup F hd`
  (`hd : b + a = d`), the integral of `f` over `V(𝔸)` for `normalizedHaarMeasure` is
  `∫ X, f(u(X)) d(rectangleMeasure F b a)(X)` over `X ∈ M_{b×a}(𝔸)`. Here `u(X)` is the point
  with coordinates `X` (`GeneralLinearBlockUnipotent.adelicCoordinates`).

- `adjacentMergeLeviPoint C j h X`, for `X ∈ M_{b×a}(𝔸)`: the adelic point of `GL_N` that is the
  two-block unipotent matrix `[[1, X], [0, 1]]` of `GL_{b+a}(𝔸)` in the merged block of `D`
  (`blockShapeSingleEmbedding`) and the identity in the other blocks. Equivalently it is `1 + X`,
  with `X` placed in the rows of block `j` and the columns of block `j + 1` of `C`.

- `integral_adjacentMergeLevi_eq_rectangle C j h f`: with `L = leviUnipotent (blockShapeWeight C)
  (blockShapeWeight D)`,

  `∫_{x ∈ L(𝔸)} f(x) dx = ∫_{X ∈ M_{b×a}(𝔸)} f(adjacentMergeLeviPoint C j h X) d(rectangleMeasure F b a)(X)`,

  where `dx` is `normalizedHaarMeasure F GL_N L`.

- `intertwiningIntegral_adjacentSwap_eq_rectangle`: let `B` be a block shape, `s` the
  transposition `B.adjacentSwap j h` and `C = B.permute s`. Take the hypotheses of
  `intertwiningIntegral_adjacentSwap_eq_integral_levi`: the standard parabolic
  `blockParabolicScheme (blockShapeWeight B)` with the Iwasawa compact
  `AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B`, the source and target
  radicals, continuity of `φ`, and invariance of `φ` under `U(𝔸)`. Let
  `w = permPoint (B.blockPermutation s)`. Then the elementary intertwining integral is

  `hK.intertwiningIntegral iU jV w φ λ g = ∫_{X ∈ M_{b×a}(𝔸)} φ_λ(w⁻¹ · adjacentMergeLeviPoint C j h X · g) d(rectangleMeasure F b a)(X)`,

  with `b = C.size j` and `a = C.size (j + 1)`. This has the form of the two-block formula
  `intertwiningIntegral_blockSwap_matrix` of `GeneralLinearResidualBlockSwapMatrixIntegral`.

The integral identities use the totalized Bochner integral, which is zero for a
nonintegrable integrand. The intertwining identity describes the classical integral
where the kernel is absolutely integrable.

## Proof

The transport theorem follows the proof of
`measurePreserving_adelicSubgroupIso_normalizedHaarMeasure` for an arbitrary isomorphism `a`. The
image of Haar measure under `a` is a Haar measure. `a` carries the rational subgroups onto each
other, so `LeftCosetSpace.measurePreserving_discreteQuotientMeasure` matches the quotient masses of
the two fundamental domains. Then `normalizedHaarMeasureFrom_eq` and `Measure.map_smul` conclude.

`integral_eq_rectangle_of_eq_twoBlock` substitutes `V` and `d`. It then uses that
`rectangleMeasure F b a` is the image of `normalizedBlockHaarMeasure` under the coordinate
homeomorphism (`rectangleMeasure_eq_map'`) and applies `integral_map_equiv`.

The weight identities are computed coordinatewise. `oneCutWeight_adjacentMergeCut` writes a
coordinate of `GL_{b+a}` as `inl x` or `inr x` of `Fin b ⊕ Fin a`. For
`blockShapeWeight_eq_standardBlockWeight_insert`, inserting a cut not among the cuts of `D`
subtracts `[cut < k]` from the standard weight. The standard weight of the cuts of `D` is
`blockShapeWeight D` (`standardBlockWeight_eq_blockShapeWeight`). At `C.index i y` this is
`-i + [j < i]` (`blockShapeWeight_adjacentMerge_index`). By `adjacentMergeCut_lt_index_iff` the
correction is `[j < i]`, which leaves `-i`.

`adjacentMergeCut_lt_index_iff` uses two facts. The cut is the coordinate
`C.index j (b - 1)`, by `adjacent_index` for the first inner block of the merged block. The
coordinates of `C` are ordered by block (`index_lt_index_of_block_lt`) and, inside a block, by
position (the value of `C.index i y` is the size of the earlier blocks plus `y`).

For the main integral, the two weight identities rewrite `L` as the subgroup functor
`leviUnipotent e w` of `BlockShapeSingleCutLeviQuotient`, cut at `adjacentMergeCut C j h` inside
the block `m` of `D`. The isomorphism `singleCutLeviAdelicEquiv` from the one-cut radical of
`GL_{b+a}` matches the rational subgroups
(`singleCutLeviAdelicEquiv_mem_rationalSubgroup_iff`). So it is measure preserving by the
transport theorem, and the integral over `L(𝔸)` becomes an integral over the one-cut radical.
The one-cut radical is the two-block radical by `oneCutWeight_adjacentMergeCut`, and
`integral_eq_rectangle_of_eq_twoBlock` changes to matrix coordinates. The point obtained is
`adjacentMergeLeviPoint C j h X`, by `singleCutLeviAdelicEquiv_val` and the definition of the
adelic coordinates.

The intertwining statement rewrites with
`intertwiningIntegral_adjacentSwap_eq_integral_levi` and applies the main integral identity to
`x ↦ φ_λ(w⁻¹ x g)`.

## Origin

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), introduction,
printed p. 606 (PDF p. 3), motivate the study of poles along spectral paths. Section I.1,
p. 608, factors local normalized operators into elementary symmetries. Mœglin and Waldspurger,
*Spectral decomposition and Eisenstein series* (1995), §II.1.6, pp. 87 and 89–90, give the
adelic integral and its reduction in the intermediate Levi. Section I.1.13, p. 18, specifies
the rational covolume-one measure. For `GL_N`, `singleCutLeviAdelicEquiv` identifies the
integration subgroup with the radical of the two-block parabolic of the merged `GL(a + b)`.
The matrix coordinates `M_{b×a}(𝔸)` then carry the measure normalized by `M_{b×a}(F)`. Sources
`moeglin-waldspurger-1989-residual-spectrum` and
`moeglin-waldspurger-1995-spectral-decomposition`.
