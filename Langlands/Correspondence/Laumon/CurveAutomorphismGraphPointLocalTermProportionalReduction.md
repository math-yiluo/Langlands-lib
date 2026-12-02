# The one-point local term of a curve automorphism, from proportionality

The module `Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTermProportionalReduction`
(namespace `Langlands.Henniart.Laumon`) imports
`Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm` and
`Langlands.Correspondence.Laumon.ConstantGraphLocalTerm`, and proves

- `curveAutomorphismGraphPointLocalTermProportionalReduction`:
  `CurveAutomorphismGraphPointLocalTermProportionalReductionStatement`, that is,
  `CurveEndomorphismGraphPointLocalTermProportionalStatement` implies
  `CurveAutomorphismGraphPointLocalTermStatement`, both in the universe `u`.

It also proves the auxiliary lemma `length_stalk_spec_field`: the local ring of `Spec K`, `K` a
field, at its point has length `1` over itself. The theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. [Lean source](CurveAutomorphismGraphPointLocalTermProportionalReduction.lean)

## Proof

Let `ℓ`, `k`, `C`, `σ ≠ 1`, `F`, `B`, `j` and the unique point `b` of `B` be as in
`CurveAutomorphismGraphPointLocalTermStatement`, and let `y` be the image of `b` in `C` under
`(j ≫ F.ι).left`. Applying the proportionality hypothesis at `y` gives `c : End 𝟙_` with
`LT_j(h) = length 𝒪_{B,b} • c` for every endomorphism `h ≠ 𝟙 C` and every one-point part over `y`.

1. **`y` is closed.** The composite `g = (j ≫ F.ι).left : B.left ⟶ C.left` satisfies
   `g ≫ C.hom = B.hom`, which is proper; as `C.hom` is separated, `g` is proper
   (`IsProper.of_comp`), hence a closed map. Since every point of `B` is `b`, the range of `g` is
   `{y}`, which is therefore closed.
2. **The rational point at `y`.** As `k` is algebraically closed and `C` is locally of finite
   type over `k`, Mathlib's `pointOfClosedPoint C.hom y` is a section `Spec k ⟶ C.left` of
   `C.hom` with image `y` (`pointOfClosedPoint_comp`, `pointOfClosedPoint_apply`); it gives a
   rational point `x₀ : point k ⟶ C` in `Over (Spec k)` with `x₀` mapping the point of `Spec k`
   to `y`.
3. **The constant endomorphism is not the identity.** If `ConstantGraph.const x₀ = 𝟙 C`, every
   point `z` of `C` would equal its image under `const x₀`, which is `y`; then `y` would have
   coheight `0`. But a closed point of the curve `C` has coheight `1` (weil-conjectures'
   `Scheme.coheight_eq_one_of_isClosed`, for `C` smooth of relative dimension `1` over `k`).
4. **The constant endomorphism determines `c`.** Apply the hypothesis to `h = const x₀`, the
   fixed-locus presentation `ConstantGraph.constFixedLocus ℓ x₀` (fixed scheme `point k`,
   inclusion `x₀`), `B = point k`, `j = 𝟙` and the point of `Spec k`, which is its only point
   (the spectrum of a field is a singleton) and maps to `y`. The identity of `Spec k` is an open
   and a closed immersion, and its local ring has length `1` (`length_stalk_spec_field`, from
   `maximalIdeal_stalk_spec_field_eq_bot`: the local ring is a field, so it is a simple module
   over itself). So the local term of the constant endomorphism is `1 • c = c`. On the other hand
   `ConstantGraph.localTerm_traceClass_unitGraph_const_eq_one` gives the value `1` for this
   local term (the range of `j = 𝟙` is the single point of `point k`). Hence `c = 1`.
5. **Conclusion.** Applying the hypothesis to `h = σ.hom ≠ 𝟙 C`, the given `F`, `B`, `j`, `b`
   gives `LT_j = length 𝒪_{B,b} • 1`, which is the cast of `length 𝒪_{B,b}` in `End 𝟙_`
   (`nsmul_one`), the conclusion of `CurveAutomorphismGraphPointLocalTermStatement`.

## Declarations used

From the Library: `CurveEndomorphismGraphPointLocalTermProportionalStatement` and
`CurveAutomorphismGraphPointLocalTermProportionalReductionStatement` of
`Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm`;
`CurveAutomorphismGraphPointLocalTermStatement` of
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTerm`; `ConstantGraph.const`,
`ConstantGraph.constFixedLocus`, `ConstantGraph.localTerm_traceClass_unitGraph_const_eq_one` and
`maximalIdeal_stalk_spec_field_eq_bot` of `Langlands.Correspondence.Laumon.ConstantGraphLocalTerm`.
From Mathlib: `pointOfClosedPoint`, `pointOfClosedPoint_comp`, `pointOfClosedPoint_apply`,
`IsProper.of_comp`, `Module.length_eq_one_iff` and `isSimpleModule_self_iff_isUnit`. From
weil-conjectures: `Scheme.coheight_eq_one_of_isClosed`, `RationalPoint` and `point`.
