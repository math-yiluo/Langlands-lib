# Quotients of a regular local ring by part of a regular system of parameters

Module `Hironaka.Algebra.RegularSmooth.QuotientRegular`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let (R, 𝔪) be regular local, and let (fᵢ) be a finite family in 𝔪 whose classes are linearly independent in 𝔪/𝔪² over the residue field. With I = (fᵢ) and a the cardinality of the family, `quotient_span_range_of_linearIndependent` proves that R/I is regular local and dim(R/I) + a = dim R.

Extend the classes of the fᵢ to a cotangent basis and lift its complement to 𝔪. Nakayama gives generators of 𝔪, and the complement generates the quotient maximal ideal, with at most dim R − a elements. Krull's dimension inequality for quotienting by a generators gives dim R − a ≤ dim(R/I). The dimension of a Noetherian local ring is at most the number of generators of its maximal ideal, so these bounds give equality and regularity.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/QuotientRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
