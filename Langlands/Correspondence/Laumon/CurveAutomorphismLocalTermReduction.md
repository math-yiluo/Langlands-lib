# Local terms of a curve automorphism, from the lengths of the fixed scheme

Module `Langlands.Correspondence.Laumon.CurveAutomorphismLocalTermReduction`, namespace
`Langlands.Henniart.Laumon`. It imports the statement module
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm` and
`Langlands.Correspondence.Laumon.CurveFixedPoints`.
[Lean source](CurveAutomorphismLocalTermReduction.lean)

It proves

- `curveAutomorphismLocalTermReduction : CurveAutomorphismLocalTermReductionStatement.{u}`,

that is, `CurveAutomorphismGraphLocalTermStatement` implies
`CurveAutomorphismLocalTermStatement` (of `Langlands.Correspondence.Laumon.EulerPoincare`), in
the same universe `u`.

## Proof

Fix the data of `CurveAutomorphismLocalTermStatement`: `ℓ`, `k`, `C` and `σ : C ≅ C` with
`σ.hom ≠ 𝟙 C`. Then `σ.hom.left ≫ C.hom = C.hom` (`Over.w`) and `σ.hom.left ≠ 𝟙 C.left`
(`left_ne_id_of_ne_id`). The clauses of the conclusion come from
`Langlands.Correspondence.Laumon.CurveFixedPoints`:

1. finiteness of the fixed points of nonzero multiplicity:
   `finite_setOf_fixedPointMultiplicity_ne_zero σ.hom hσ`;
2. finiteness of the multiplicities: `fixedPointMultiplicity_ne_top`, with `f = C.hom`, which is
   quasi-compact and separated because it is proper;
3. the uniformizer formula at a closed fixed point: `fixedPointMultiplicity_eq_length`, with
   `C.hom` locally of finite type because it is smooth;
4. for a presentation `F` of the fixed locus, the image of `F.ι`:
   `mem_range_iff_fixedPointMultiplicity_ne_zero σ.hom F.ι F.w F.isLimit` (the field `F.w`
   of weil-conjectures' `Correspondence.FixedLocus` is the fork condition
   `F.ι ≫ 𝟙 = F.ι ≫ σ.hom` of the graph correspondence, and `F.isLimit` says it is an
   equalizer).

The local-term clause is the only one that uses the hypothesis. For `B` and `j : B ⟶ F.F` as in
the statement, `CurveAutomorphismGraphLocalTermStatement` rewrites the local term as
`Σᶠ_{b ∈ B} length 𝒪_{B,b}`. The underlying morphism of `F.ι` is a closed immersion
(`isClosedImmersion_left_of_isLimit`), so `(j ≫ F.ι).left = j.left ≫ F.ι.left` is a closed
immersion and is injective on points. Mathlib's `finsum_mem_range` turns the sum over the image
`Set.range (j ≫ F.ι).left` into a sum over the points `b` of `B`, and termwise
`length 𝒪_{B,b} = fixedPointMultiplicity σ.hom.left (F.ι.left (j.left b))` by
`length_stalk_eq_fixedPointMultiplicity` (with the open immersion `j.left`), after which both
sides agree after `ENat.toNat` and the cast to `End 𝟙_`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
