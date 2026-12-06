# The components of an snc family on a smooth scheme, at a point and at a generic point

Module `Hironaka.Resolution.Algebraic.Snc.ComponentStalks`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let `E` be an snc family on a scheme `X` smooth over a field `k`, and `E^i` a member.

At a point `x` of `E^i`, the stalk `(E^i)_x` is `(z_c)` for a regular system of parameters `z` of `𝒪_{X,x}` at which `E` is snc (`exists_stalkIdeal_component_eq_span_of_isSnc`), hence prime (`isPrime_stalkIdeal_component_of_isSnc`). For a generic point `η` of `E^i` specializing to `x`, the reduced ideal of the closure of `η` has stalk `(E^i)_x` at `x` (`stalkIdeal_vanishingIdeal_closure_eq_of_specializes`). Since `E^i` is regular, at most one component of `E^i` passes through `x` (`genericPoint_eq_of_specializes`), so the product over the components of `E^i` of their stalks at `x` raised to exponents `a η` is `(E^i)_x ^ a η₀` for the component `η₀` through `x` (`finprod_stalk_eq_of_specializes`).

At a generic point `η` of `E^i`: the maximal ideal of `𝒪_{X,η}` is `(E^i)_η` (`maximalIdeal_eq_stalkIdeal_component`); no other member contains `η` (`notMem_support_of_ne`); the closure of `η` is an integral subscheme (`isIntegral_componentIdeal_subscheme`). For any ideal sheaf `I` and any `x` in the closure of `η`, `I_x ⊆ (E^i)_x ^ (ord_η I)` (`stalkIdeal_le_pow_of_specializes`, the membership half of [Kol07, Definition–Lemma 110]): the order of `I` along the integral component is `ord_η I`, and membership follows for the prime element `z_c`.

If `k` has characteristic zero, `ord ((E^i)_η^a · J) = a + ord J` for every ideal `J` of `𝒪_{X,η}` (`ord_stalkIdeal_component_pow_mul`) and `ord ((E^i)_η^a) = a` (`ord_stalkIdeal_component_pow`): the order of elements is multiplicative on the regular local ring containing `ℚ`, and the parameter has order one.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Snc/ComponentStalks.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
