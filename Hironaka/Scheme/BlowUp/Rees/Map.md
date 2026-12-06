# The graded Rees algebra along a ring map, and `Proj.map` over degree zero

Module `Hironaka.Scheme.BlowUp.Rees.Map`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

## Main results

For a ring map `φ : R → S` and ideals `I ⊆ R`, `J ⊆ S` with `I.map φ ≤ J`, the graded Rees map `reesAlgebra.mapOfLe φ hIJ : grading I →+*ᵍ grading J` (defined in `Hironaka.Scheme.BlowUp.Rees.Defs`) applies `φ` to coefficients (`reesAlgebra.coe_mapOfLe_apply`) and so sends `a t` to `φ(a) t` (`reesAlgebra.mapOfLe_degreeOne`). It is functorial: `reesAlgebra.mapOfLe_id` and `reesAlgebra.mapOfLe_comp`. On constants it is `φ` under the identifications `grading I 0 ≅ R`, `grading J 0 ≅ S` (`reesAlgebra.coe_mapOfLe_gradingZeroEquiv_symm`).

`reesAlgebra.irrelevant_le_map_mapOfEq`: if `I.map φ = J`, the irrelevant ideal of `Rees(J)` lies in the image under `mapOfLe` of that of `Rees(I)`. This is the hypothesis under which Mathlib's `Proj.map` gives `Proj Rees(J) ⟶ Proj Rees(I)`. Proof: by `reesAlgebra.irrelevant_le_span_degreeOne` it suffices to treat the degree-one elements `b t`, `b ∈ J = I S`, and induction on `Ideal.span` writes them as `S`-combinations of the images `φ(a) t`.

For graded rings `𝒜`, `ℬ` over `ℕ` and a graded ring map `f : 𝒜 →+*ᵍ ℬ`:

- `GradedRingHom.zeroRingHom f : 𝒜 0 →+* ℬ 0` is the restriction to degree zero, with `GradedRingHom.coe_zeroRingHom_apply`.
- `AlgebraicGeometry.Away.map_fromZeroRingHom`: `HomogeneousLocalization.Away.map f s` sends the degree-zero constants `x/1` to `f(x)/1`.
- `AlgebraicGeometry.Proj.hironaka_map_toSpecZero`: under the hypothesis `irrelevant ℬ ≤ (irrelevant 𝒜).map f`, `Proj.map f hf ≫ Proj.toSpecZero 𝒜 = Proj.toSpecZero ℬ ≫ Spec.map (zeroRingHom f)`. It is checked on the affine cover `Proj.mapAffineOpenCover`; on each chart `D₊(f x)` both composites are `Spec` of `x ↦ f(x)/1` (`AlgebraicGeometry.Proj.hironaka_awayι_map_toSpecZero`, from Mathlib's `awayι_comp_map` and `awayι_toSpecZero`).

## Watch for

The graded map needs only `I.map φ ≤ J`, with no condition on `φ`; the `Proj.map` hypothesis needs equality `I.map φ = J`. The square for `Proj.toSpecZero` holds for any graded ring map satisfying the irrelevant-ideal hypothesis, not only Rees maps.

## References

[Sta, Tags 01OF and 0804]; [Hau14, Definition 4.6].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Rees/Map.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Proj.awayι_map_toSpecZero` is `AlgebraicGeometry.Proj.hironaka_awayι_map_toSpecZero` here; `AlgebraicGeometry.Proj.map_toSpecZero` is `AlgebraicGeometry.Proj.hironaka_map_toSpecZero` here.
- The header comment of the file says where it was copied from and what was changed.
