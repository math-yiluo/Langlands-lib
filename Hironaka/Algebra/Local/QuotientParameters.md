# Regular quotients of a regular local ring

Module `Hironaka.Algebra.Local.QuotientParameters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

If R and R/I are regular local, `IsRegularLocalRing.exists_span_eq_maximalIdeal_and_eq_span_image_lt` finds a regular system of parameters x₀, …, xₙ₋₁ of R and c ≤ n with I = (xᵢ : i < c) (Stacks Project, Tag 00NR).

Lift a minimal generating family of the maximal ideal of R/I to R. Together with classes from I these lifts span 𝔪/𝔪². Choose a basis of the span of the classes of I, extend it to a full cotangent basis, and lift with the I-part first. Nakayama gives a regular system of parameters. Its initial segment generates J ⊆ I. Cotangent dimension counting bounds dim R/J above by dim R/I, and the surjection gives the reverse bound. The quotient R/J is a regular local domain, so I/J = 0 by `Ideal.eq_bot_of_ringKrullDim_quotient_eq`: in a Noetherian local domain, a nonzero proper ideal contains a nonzero element whose principal quotient already drops the dimension.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/QuotientParameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
