# The intertwining integral of the reversal inside segments

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentIntegral`, namespace
`Langlands.NormalizedIntertwining.Archimedean.Stages`. Notation as in `SegmentStageFamily.md`
and `SegmentReversalBlocks.md`.

## Main result

`segIntegral`: let `μ` be an additive Haar measure on `F`, `c ∈ ℂ^m` and `s` a parameter of the
segment shape. For each segment `i`, let `A_i` be a map of `(𝔤, K)`-modules at the parameter
`segU c s i` that is given by the intertwining integral of the reversal `Fin.revPerm` of the
segment (`IsIntertwiningIntegral μ Fin.revPerm`). Let `f` be a `K`-finite function of the block
induction of the copies of the `π_i` at `s`. Then for every `g ∈ GL_N(F)` the function

`x ↦ f(w̃⁻¹ · n_w(x) · g)`,

with `w̃ = weylRepresentative F B₀ w` and `n_w = inversionRadical F B₀ w`, is integrable over the
inversion coordinates of `w = segmentReversal k` for the product measure `μ^{⊗}`. Its integral
is `stageMap C₀ (segZ c s) (⊗_i inducedMapExtend (A_i)) f g`. So the standard intertwining
integral of the reversal inside segments converges absolutely on `K`-finite functions at every
parameter where the integrals of the segments do, and it is the induced map of these integrals.

## Proof

1. Coordinates. `segCoordFunctions` is the measurable equivalence that reads the functions on
   the inversion coordinates of `w` separately in each segment, through
   `segmentInversionCoordinatesEquiv`. It preserves the product measures
   (`measurePreserving_segCoordFunctions`, built from `measurePreserving_piUncurry'`, the
   uncurrying of a product of product measures). `segCoordFunctions_apply` and
   `segCoordFunctions_symm_apply` give its values.
2. Block form of the integrand. By `weylRepresentative_segmentReversal'` and
   `inversionRadical_segmentReversal'`, `w̃⁻¹ n_w(x)` is the block diagonal matrix of the
   corresponding elements of the segments. `normalizedDeterminantAbs_weyl_radical` (from
   `norm_det_titsLift` and `normalizedDeterminantAbs_eq_one_of_norm`) shows that the normalized
   absolute determinant of `w̃⁻¹ n_w(x)` is `1`. Write `g = q κ` in the Iwasawa decomposition
   along the segment block shape. Then `f(w̃⁻¹ n_w(x) g)` is the inducing character of `q` times
   the slice of `f` at `κ`, evaluated at the block diagonal element times the Levi component of
   `q`.
3. Products. `segIntegral_prodSpan`: on the span of products of the inductions of the segments,
   the integral over the coordinates of the segments is integrable and equals
   `⊗_i inducedMapExtend (A_i)`. On a product `∏_i v_i` the integral is the product of the
   integrals of the segments (`Integrable.fintype_prod_dep`, `integral_fintype_prod_eq_prod`),
   which are the values of the `A_i`. The general case follows by `prodSpan_induction`.
4. The slice of `f` at a unitary point lies in the span of products of the inductions of the
   segments with parameters `segU c s i` (`slice_mem_prodSpan_of_flatten`). Combining 1–3
   gives the integrability and the formula.

## Source

Mœglin–Waldspurger (1989), §I.8, p. 633, and §I.11, p. 640: the operator of the reversal inside
segments is the product of the operators of the segments, by induction in stages.
