# `R̂ ≅ K⟦X₁, …, X_d⟧` for a regular local ring containing `ℚ`

Module `Hironaka.Algebra.Local.CohenIso`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a Noetherian local ring with residue field K, and let x₁, …, x_d generate 𝔪 with d = dim R (a regular system of parameters). Let K act on R̂ by any algebra structure lifting K ≅ R̂/𝔪R̂ (`hι : IsCoefficientAlgebra R`), and let Φ : K⟦X₁, …, X_d⟧ → R̂ be the map sending Xᵢ to xᵢ, which is surjective (`cohenMap_surjective_of_residue`, another file).

## Main results

- `IsLocalRing.isNoetherianRing_adicCompletion_of_residue`: R̂ is Noetherian, as a quotient of K⟦X⟧ (only that x generates 𝔪 is used).
- `IsLocalRing.ringKrullDim_adicCompletion_eq`: if R̂ is Noetherian, dim R̂ = dim R ([Sta, Tag 07NV]). R → R̂ is flat, hence has going down, and the height formula for 𝔪̂ over 𝔪 has a zero fibre term because R̂/𝔪R̂ is a field.
- `IsLocalRing.cohenMap_injective_of_residue`: Φ is injective. A nonzero F in the kernel would make R̂ a quotient of K⟦X⟧/(F), of dimension at most d − 1, against dim R̂ = d.
- `IsLocalRing.cohenEquivOfResidue`: Φ as a ring isomorphism ([Kol07, Definition 55]).
- `IsLocalRing.isRegularLocalRing_adicCompletion_of_residue`: R̂ is regular, being isomorphic to K⟦X⟧.
- `IsLocalRing.ordElem_mul_of_residue`: ord(fg) = ord f + ord g in R. The order is unchanged by R → R̂ and by ring isomorphisms of local rings (`IsLocalRing.ordElem_ringEquiv`), and on K⟦X⟧ it is the power-series order, which is additive.

With [Algebra ℚ R], the same results for the chosen coefficient field: `IsLocalRing.isNoetherianRing_adicCompletion`, `IsLocalRing.cohenMap_injective`, `IsLocalRing.cohenEquiv`, `IsLocalRing.isRegularLocalRing_adicCompletion_of_span`, `IsLocalRing.ordElem_mul_of_span`. For R a regular local ring containing ℚ, a regular system of parameters is chosen, giving the instance `IsLocalRing.isRegularLocalRing_adicCompletion` (R̂ is regular) and `IsLocalRing.ordElem_mul_of_algebraRat` (the order is multiplicative on R).

## Watch for

The general results hold for any coefficient field satisfying `IsCoefficientAlgebra R`, not only the one built from ℚ ⊆ R. Neither the general Cohen structure theorem nor the associated graded ring is used.

## References

[Kol07, Definition 55]; [Sta, Tag 07NV].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CohenIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
