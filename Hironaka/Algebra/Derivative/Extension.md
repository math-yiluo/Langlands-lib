# The derivative of an ideal under a formally smooth extension

Module `Hironaka.Algebra.Derivative.Extension`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let k → A → B be a tower of commutative algebras, and write D(J) for the k-derivative ideal. If B is formally smooth over A, `Derivation.exists_retraction_mapBaseChange` splits the map B ⊗ₐ Ω₍A/k₎ → Ω₍B/k₎. Exactness and vanishing of first cotangent homology give injectivity, and projectivity of Ω₍B/A₎ supplies the splitting. Composing a functional with the retraction extends each k-derivation of A to B (`Derivation.exists_extension_of_formallySmooth`). Hence D(J)B ⊆ D(JB).

Conversely, if Ω₍A/k₎ is finite projective, every k-derivation A → B is a B-linear combination of k-derivations A → A composed with A → B (`Derivation.mem_span_range_compDer_of_projective`). The proof writes Ω₍A/k₎ as a retract of a finite free module. Applying the spanning statement to restrictions of derivations on B and the Leibniz rule to generators of JB gives D(JB) ⊆ D(J)B.

`Ideal.derivative_map_of_formallySmooth` combines the two inclusions under both hypotheses. `Ideal.derivative_map_mvPolynomial` specializes the equality to a multivariable polynomial algebra, still assuming finite projectivity of Ω₍A/k₎.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Derivative/Extension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
