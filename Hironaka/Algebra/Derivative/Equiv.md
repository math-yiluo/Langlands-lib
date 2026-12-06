# The derivative ideal along an algebra isomorphism

Module `Hironaka.Algebra.Derivative.Equiv`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For commutative k-algebras A and B and a k-algebra isomorphism e : A ≃ B, `Derivation.conjAlgEquiv` transports an A-valued derivation δ of A to the B-valued derivation e ∘ δ ∘ e⁻¹ of B. The Leibniz identity is transported through e.

For an ideal J of A, `Ideal.derivative_map_algEquiv` says that the derivative of e(J) is the image of the derivative of J. Both inclusions follow by transporting values of derivations, using e and e⁻¹ in opposite directions. `Ideal.derivativeIter_map_algEquiv` gives the same equality for the r-fold derivative by induction on r. The comparison here is for algebra isomorphisms, not arbitrary algebra homomorphisms.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Derivative/Equiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
