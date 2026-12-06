# Parameter algebra in a regular local ring

Module `Hironaka.Scheme.Snc.ParameterAlgebra`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a regular local ring and z₀, …, zₙ₋₁ a regular system of parameters: 𝔪 = (z₀, …, zₙ₋₁) and n = dim R [Kol07, Definition 24]. Each z_c is nonzero and prime (`ne_zero_of_parameters`, `prime_of_parameters`), and has order one (`ordElem_parameter`). Distinct parameters do not divide each other (`not_dvd_of_ne`, from the fact that z_d does not lie in the ideal of the other parameters), so a parameter outside s does not divide a monomial in the parameters of s (`not_dvd_prod_pow`). By induction on s and primality, `prod_pow_dvd_of_forall_dvd` assembles divisibilities z_c^{a_c} ∣ f for c ∈ s into ∏_{c∈s} z_c^{a_c} ∣ f. A divisor of z_c^N not divisible by z_c is a unit (`isUnit_of_dvd_pow_of_not_dvd`). For any domain, `prod_dvd_of_forall_dvd_of_pairwise` does the same assembly for factors each of which is a unit or a power of a prime dividing none of the other factors.

For a prime element p of a domain, `le_pow_of_le_ordAlong_span_singleton` gives the membership half of the order along a subvariety [Kol07, Definition 47]: if m ≤ ord₍ₚ₎ I, the order of I in the localization at (p), then I ⊆ (p)^m. An element f ∈ I satisfies t s f ∈ (p^m) with t, s ∉ (p), and p^m ∣ f because p is prime. `le_pow_of_le_ordAlong_of_eq_span` is the same statement for a prime ideal P with P = (p). Only principal primes are covered.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/ParameterAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
