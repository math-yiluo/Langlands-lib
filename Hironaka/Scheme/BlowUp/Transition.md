# Chart transitions of the affine blow-up algebras

Module `Hironaka.Scheme.BlowUp.Transition`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

## Main results

For a commutative ring `R`, an ideal `I` and `a, b ∈ I`, the file builds the `R`-algebra isomorphism `affineBlowUpAlgebra.transitionEquiv I ha hb : R[I/a]_{b/a} ≃ₐ[R] R[I/b]_{a/b}` that glues two charts of the blow-up. Both sides are identified with one subalgebra of `R_{ab}`.

General maps, for `a ∣ c`:

- `awayToAwayₐ x c h : R_x →ₐ[R] R_c` for `x ∣ c`, and `affineBlowUpAlgebra.toAway I hac : R[I/a] →ₐ[R] R_c`, with `toAway_frac_mul`: the image of `x/a` times `a` is `x`. `isUnit_toAway_frac`: the image of `x/a` is a unit when `x ∣ c`.
- `affineBlowUpAlgebra.embed I hac s hs : R[I/a]_s →ₐ[R] R_c`, for `s ∈ R[I/a]` whose image in `R_c` is a unit. `embed_injective`: it is injective when `c = s · aᵐ` in `R[I/a]`. An element `w/sᵏ` in the kernel has `cʲ w = 0` in `R[I/a]`, because `a` is a nonzerodivisor of `R[I/a]`; then `s` a unit and `a` a nonzerodivisor in the localization give `w = 0`.
- `range_embed_le_of`, `range_embed_le`, `range_embed_eq`: for `a ∣ c` and `b ∣ c`, the images of `R[I/a]_{b/a}` and `R[I/b]_{a/b}` in `R_c` coincide, since `x/a = (x/b)(a/b)⁻¹` and `a/b` inverts `b/a`.

The transition, with `c = ab`:

- `embedAB`, `embedBA`: the embeddings into `R_{ab}`, injective (`embedAB_injective`, `embedBA_injective`, from `ab = (b/a)a²` in `R[I/a]`, `algebraMap_mul_eq_frac_mul_sq`) with equal ranges (`range_embedAB_eq`).
- `transitionEquiv` is the composite through the common image (`embedBA_transitionEquiv`).
- `transitionEquiv_spec`: `e(x/a) · (a/b) = x/b` for `x ∈ I`. `transitionEquiv_unique`: it is the only `R`-algebra isomorphism with this property, since a map out of `R[I/a]_{b/a}` is determined on the generators `x/a` and `a/b` is a unit.

## Watch for

No hypothesis on `R`, `a`, `b`: zero divisors are allowed. The unlocalized map `R[I/a] → R_{ab}` need not be injective; injectivity holds only after localizing at `b/a`.

## References

[Hau14, Definition 4.13].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Transition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
