# Colon and saturation of ideal sheaves; transforms under a blow-up

Module `Hironaka.Scheme.BlowUp.Transform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

## Main results

The file develops the two operations from which the transforms of `Hironaka.Scheme.BlowUp.Transform.Defs` come: the colon `I.hironakaColon K = (I : K)` and the saturation `I.saturate K = ⨆ᵢ (I : Kⁱ)` of ideal sheaves on a scheme `X`.

Ring level:

- `AlgebraicGeometry.le_colon_iff_mul_le`: `J ≤ (I : K) ↔ J K ≤ I`.
- `AlgebraicGeometry.map_colon_of_fg`: for `J` finitely generated and `S` a localization of `R`, `(I : J) S = (I S : J S)`. For `⊇`, clear denominators on each generator.
- `Ideal.IsInvertible.fg`: an invertible ideal is finitely generated. It is principal on finitely many basic opens covering `Spec A`, and their generators span it.
- `AlgebraicGeometry.iSup_colon_pow_eq`: `⨆ᵢ (I S : f(s)ⁱ)` is the pullback to `S` of the extension of `I R_s` to `S_{f(s)}`.
- `AlgebraicGeometry.iSup_colon_pow_span_singleton_eq`: in a domain, for `h` prime with `h ∤ g`, `⨆ᵢ ((hᵏ g) : hⁱ) = (g)`, using `dvd_of_dvd_mul_pow`.

Sheaf level:

- `le_colon_iff_mul_le`, with `le_colon_self`, `colon_mul_le`, `colon_mono_left`, `colon_anti_right`, `colon_top` and `colon_colon`: `((I : K) : L) = (I : K L)`.
- `ideal_colon_of_fg`: if every `K(U)` is finitely generated, the sections of `(I : K)` on an affine open are `(I(U) : K(U))`; by `map_colon_of_fg` that family is itself an ideal sheaf. `ideal_colon_of_isInvertible` is the case of invertible `K`.
- `ideal_saturate`, `saturate_mono_left`, `saturate_eq_self_of_colon_eq`, and `ideal_saturate_of_isInvertible`: for invertible `K` with `K(U) = (e)`, the saturation has sections `⨆ᵢ (I(U) : eⁱ)`.
- `pow_mul_colon_of_dvd`: if `Eᶜ ∣ I` then `Eᶜ (I : Eᶜ) = I`. `colon_pow_eq_of_mul_eq`: for invertible `E`, `Eᶜ K = I` implies `(I : Eᶜ) = K`, by cancelling a local nonzerodivisor generator.
- `coe_support_saturate`: on a locally Noetherian `X`, the support of `I.saturate K` is the closure of `V(I) ∖ V(K)`. If a point had an affine neighbourhood missing `V(I) ∖ V(K)`, then `K(V)ⁿ ≤ I(V)` there and the saturation would be the unit ideal; conversely, at a point of `V(I) ∖ V(K)` the prime contains `I(U)` but misses some `k ∈ K(U)`, so `z kⁱ ∈ I(U)` forces `z` into it.

Transforms along `π : B ⟶ X` with divisor `E`: `controlledTransformAlong_zero` (control `0` gives the total transform `J.comap π`), `comap_le_controlledTransformAlong`, `controlledTransformAlong_le_strictTransformAlong`, `controlledTransformAlong_mono` in the control, and the chart formula `ideal_controlledTransformAlong_of_appLE`: for invertible `E` generated on `U'` by the image of `a ∈ Γ(X, U)`, the sections are `(J(U) Γ(U') : (π♯a)ᵐ)`.

`Scheme.IdealSheafData.markedTransform J D m` is the controlled transform of `J` with control `m` along `D.blowUpπ` with respect to `D.exceptionalDivisor`.

## Watch for

`markedTransform` is defined for every `m`; only when `Fᵐ` divides the total transform does `Fᵐ · markedTransform = π^* J` hold.

## References

[Hau14, Definitions 6.1, 6.2, 6.8, Lemma 6.3, Remark 6.9]; [Hir64, Ch. 0, §5, p. 142]; [Kol07, Definition 60]; [Sta, Tag 080D].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Transform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.mul_le_self_left` is `AlgebraicGeometry.Scheme.IdealSheafData.hironaka_mul_le_self_left` here.
- The header comment of the file says where it was copied from and what was changed.
