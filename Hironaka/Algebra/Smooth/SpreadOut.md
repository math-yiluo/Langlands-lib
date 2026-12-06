# Spreading out generators of the Kähler differentials from a point

Module `Hironaka.Algebra.Smooth.SpreadOut`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a commutative k-algebra S and a family vᵢ ∈ S, suppose the images of dvᵢ generate the differential module after localization at a submonoid M. The theorem `exists_smul_mem_span_of_localized` clears denominators to show that each differential over S has an M-multiple in the span of the dvᵢ. When Ω_{S/k} is finite, `exists_mem_forall_smul_mem_span` takes the product of the multipliers for a finite generating family and obtains one multiplier s ∈ M for the whole module. By `span_eq_top_of_forall_smul_mem`, the dvᵢ then generate over S[1/s], or any localization inverting s.

Differentials localize by scalar extension, so finiteness is preserved (`finite_kaehlerDifferential_of_isLocalization`). At a local k-algebra T with finite differentials, `span_eq_top_of_basis_tensor` uses Nakayama: if the residue classes of the indicated differentials form a basis of the fiber, the differentials generate over T.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Smooth/SpreadOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
