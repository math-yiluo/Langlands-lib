# The completion of `U₁(p)` at `(p, p)` is the graph of `φₚ`

Module `Hironaka.Resolution.Algebraic.MaximalContact.GraphOfAutomorphism`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`coefficientField_ext` says that two k-algebra maps from the residue field at a closed point to the completed stalk agree if their reductions agree. The residue field is algebraic and separable over the characteristic-zero ground field, so formal unramifiedness gives this uniqueness.

`conditions_formalAutomorphism_symm` ([Kol07, 95]) makes precise "the completion of U₁(p) at (p, p) is the graph of φ_p". Let X be smooth of relative dimension n over k, m ≥ 1, I MC-invariant, p a closed point with ord_p I ≥ m, and x₁, x₁′ ∈ MC(I)_p with H_p = (x₁), H′_p = (x₁′), (x₁′, y) a regular system of parameters, and every component of E through p of the form (y_j) at p. Let ψ, ψ′ be an étale neighbourhood pair of p over k whose stalk maps agree modulo the maximal ideal, satisfy ψ*(x₁, y) = ψ′*(x₁′, y), and have bijective completions. Then φ, the inverse of `EtaleNbhdPair.formalAutomorphism`, satisfies (91.1)–(91.4) of [Kol07, Definition 91]: φ(Ĥ′) = Ĥ, φ(Î) = Î, φ(Ê_i) = Ê_i for every i, and h − φ(h) ∈ MC(I)^ for every h.

Proof: φ sends x₁′ to x₁, fixes y and is trivial modulo the maximal ideal, so it fixes the coefficient field by `coefficientField_ext`. In the power-series chart of (x₁′, y) it is the substitution X₀ ↦ X₀ + (x₁ − x₁′), trivial modulo the completed MC(I); this gives φ(Î) = Î (Proposition 94) and the congruence, and the other identities come from the principal generators.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/GraphOfAutomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
