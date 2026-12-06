# The principal case of the weak transform

Module `Hironaka.Scheme.BlowUp.Transform.WeakTransform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

## Main results

Let `π : B ⟶ X` with `B` locally Noetherian, `E` an invertible ideal sheaf on `B`, and `J` an ideal sheaf on `X` that is locally principal (principal on an affine neighbourhood of every point). Write `N` for the exceptional order `exceptionalOrderAlong π E J`.

- `weakTransformAlong_eq_strictTransformAlong_of_locally_principal`: if the closed subscheme `V(E)` is integral, the weak transform of `J` equals its strict transform.
- `weakTransformAlong_eq_strictTransformAlong_of_locally_principal'`: the same with `V(E)` irreducible and all its stalks regular local rings, which makes `V(E)` integral (`isIntegral_subscheme_of_isRegularLocalRing_stalk`). No regularity of `B` or `X` is assumed.

Proof: since the colons `(J* : Eⁱ)` increase with `i`, it suffices to show `(J* : E^(N+1)) ≤ (J* : E^N)`; `colon_colon` then gives `(J* : E^(N+i)) = (J* : E^N)` for all `i`. This is checked on charts `U'` where `J* = (f*)` and `E = (e)` with `e` a nonzerodivisor (`exists_chart_of_locally_principal`).

- If `U'` misses `V(E)`, `e` is a unit.
- If `{c | Eᶜ ∣ J*}` is bounded, then `E^N ∣ J*` and `E^(N+1) ∤ J*`. On a chart meeting `V(E)`, `E(U')` is prime (`isPrime_ideal_of_isIntegral_subscheme`), and `e^(N+1) ∤ f*` there because divisibility on one chart meeting `V(E)` would spread to all of `B` (`comap_le_pow_succ_of_chart`). Then `mul_pow_mem_span_of_mul_pow_succ_mem` cancels one power of the prime `e`.
- If the set is unbounded, `N = 0` and every power of `e` divides `f*`; `mem_span_of_mul_mem_of_forall_pow_dvd`, by stabilization of `(f*) : eⁱ` in the Noetherian ring `Γ(U')`, gives `(f* : e) = (f*)`.

## Auxiliary results

- `le_pow_of_pow_dvd` (`Eᶜ ∣ I → I ≤ Eᶜ`) and, for invertible `E`, `pow_dvd_of_le_pow_of_isInvertible` (`I ≤ Eᶜ → Eᶜ ∣ I`, with quotient `(I : Eᶜ)`); `ideal_le_pow_of_le` restricts such containments to smaller affine opens.
- `comap_le_pow_succ_of_chart` (with `ideal_comap_le_pow_succ_of_le`): for `V(E)` integral and `J* ≤ E^N`, if `J* ≤ E^(N+1)` on one affine open meeting `V(E)`, then everywhere. Two such opens meet in a nonempty open of the irreducible `V(E)`, and on an integral scheme a section vanishing on a nonempty open vanishes (`mem_ideal_of_map_mem_of_isIntegral_subscheme`).
- `ideal_eq_top_of_forall_notMem`: `E(U) = Γ(U)` on an affine open missing `V(E)`.
- `mem_nonZeroDivisors_of_span_singleton_eq` and `locally_principal_of_forall_principal`.

## Watch for

The exceptional order is a supremum in `ℕ`, so it is `0` when every power of `E` divides `J*`; the unbounded case is handled separately and needs `B` locally Noetherian.

## References

[Hau14, Remark 6.9]; [Hau14, Definition 6.2]; [Hir64, Ch. 0, §5, p. 142].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Transform/WeakTransform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
