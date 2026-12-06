# The birational transform of a smooth hypersurface through the centre

Module `Hironaka.Resolution.Algebraic.MaximalContact.Transform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of fixed relative dimension over a characteristic-zero field, and let a smooth center Z be scheme-theoretically contained in a smooth divisor H. `strictTransform_eq_markedTransform_one` identifies the saturation defining the strict transform of H with the colon by one power of the exceptional ideal. Locally over the center, the pullback of a generator of H is divisible by the exceptional equation, but not by its square (`stalkIdeal_comap_not_le_exceptionalDivisor_sq`). The exceptional equation is prime in the relevant regular stalk, so the saturation subtracts exactly that one factor. Away from the exceptional support the ideal being divided out is the unit ideal.

`isSmoothDivisor_strictTransform_of_le` shows that the strict transform remains a smooth divisor. Its closed subscheme is the blow-up of H in the restricted center, via the closed immersion into the ambient blow-up, and has the expected relative dimension for positive ambient dimension. In relative dimension zero a smooth divisor has unit ideal, so its strict transform is empty.

Supporting results: `isSmoothDivisor_exceptionalDivisor_of_smooth` (the exceptional divisor of the blow-up of a smooth k-scheme along a smooth centre is a smooth divisor); `colon_pow_le_colon_of_prime` (for a prime nonzerodivisor y not dividing u′, every colon (u′y : yⁱ) lies in (u′y : y)); `algebraMap_transformElem_notMem_map_span_x` (the ring-level chart statement behind the multiplicity-one result); and, for a smooth divisor H, `IsSmoothDivisor.ord_eq_one` (order one at each point of its support), `IsSmoothDivisor.ordAlongEq_one_of_le`, `IsSmoothDivisor.locally_principal` and `IsSmoothDivisor.eq_top_of_smoothOfRelativeDimension_zero`; `Hironaka.Snc.isSmoothDivisor_top` says the unit ideal is a smooth divisor.

## References

[Kol07, Theorem 80 (1), 58.1, 60.1]; [Wlo05, Lemma 2.7.4 (2)–(3)].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Transform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
