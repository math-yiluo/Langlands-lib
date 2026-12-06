# Monomials of an snc family are ideal sheaves of snc divisors

Module `Hironaka.Resolution.Algebraic.Snc.MonomialComponents`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a Noetherian scheme, `DivisorFamily.components` replaces each family member by its reduced irreducible components, indexed lexicographically by member and component. `monomial_eq_prod_components` flattens the iterated component product to a single product over this new family, with exponents read at the corresponding generic points.

`isSnc_components`: the component family of an snc family is snc. Each component is regular and has the stalk of its member at each of its points, and distinct components of one member are disjoint. The original adapted coordinates therefore suffice. `isIdealOfSncDivisor_monomial` applies this family to the componentwise monomial to exhibit its SNC-divisor ideal structure. Over a characteristic-zero field on a smooth ambient, `IsIdealOfSncDivisor.comap_of_smooth` preserves that structure under smooth pullback, since the family stays SNC and inverse image commutes with products and powers.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Snc/MonomialComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
