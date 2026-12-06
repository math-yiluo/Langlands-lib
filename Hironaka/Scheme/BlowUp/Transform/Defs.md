# Transforms of ideal sheaves under a blow-up

Module `Hironaka.Scheme.BlowUp.Transform.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `π : B ⟶ X`, an ideal sheaf `E` on `B` and `J` on `X`, with total transform `J.comap π`:

- `strictTransformAlong J π E` is the `E`-power saturation `⨆ᵢ (J.comap π : Eⁱ)`.
- `controlledTransformAlong J π E c` is the colon `(J.comap π : Eᶜ)` by one power.
- `exceptionalOrderAlong π E J` is `sSup {c | Eᶜ ∣ J.comap π}` in `ℕ`; when the set is unbounded (`J.comap π = 0`) this is `0`.
- `weakTransformAlong J π E` is the controlled transform with that exponent as control.

Along the blow-up `f = D.blowUpπ` with `E = D.exceptionalDivisor`: `weakTransform J D`, `hironakaStrictTransform Y D`, and, for `E` on `X`, `reducedTransform E D`, the vanishing ideal of `f⁻¹(|E|) ∪ f⁻¹(|D|)` (Hironaka's `red(f⁻¹(E) ∪ f⁻¹(D))`).

Watch for: for a disconnected centre, `weakTransform` divides by one power of the whole exceptional divisor (the least order along its components); this is Kollár's componentwise division only when all those orders agree.

The definitions follow [Hau14, Definitions 6.2 and 6.8] and [Hir64, Ch. 0, §5, p. 142].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Transform/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.strictTransform` is `AlgebraicGeometry.Scheme.IdealSheafData.hironakaStrictTransform` here.
- The header comment of the file says where it was copied from and what was changed.
