# The order under local homomorphisms reflecting the powers of the maximal ideal

Module `Hironaka.Algebra.Local.OrderFlat`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a ring map φ : A → B of local rings, `IsLocalRing.OrdFaithful` φ requires φ⁻¹(𝔪_Bʳ) ⊆ 𝔪_Aʳ for every natural r. Then ord_B(JB) ≤ ord_A(J) (`IsLocalRing.ord_map_le_of_ordFaithful`); if φ is moreover local, the reverse inclusion holds as well (`OrdFaithful.comap_pow_eq`) and `IsLocalRing.ord_map_eq_of_ordFaithful` gives ord_B(JB) = ord_A(J). The predicate is preserved by composition, holds for ring isomorphisms and their compositions, and passes from ψ∘φ to φ when ψ is local (`OrdFaithful.of_comp`). The localization at primes of a bijective ring map has it (`IsLocalRing.ordFaithful_localRingHom_of_bijective`), being inverted by the local map induced by the inverse.

For a flat local algebra map A → B with 𝔪_A B = 𝔪_B, `IsLocalRing.ordFaithful_of_flat_of_map_maximalIdeal_eq` follows from faithful flatness: 𝔪_Bʳ = 𝔪_Aʳ B and 𝔪_Aʳ B ∩ A = 𝔪_Aʳ; hence ord_B(JB) = ord_A(J) (`IsLocalRing.ord_map_eq_of_flat_of_map_maximalIdeal_eq`). The form `IsLocalRing.ordFaithful_algebraMap_atPrime_of_flat` applies when a flat A-algebra D has a prime Q equal to 𝔪_A D: the map A → D_Q is then local and 𝔪_A D_Q = Q D_Q is its maximal ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/OrderFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
