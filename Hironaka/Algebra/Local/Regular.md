# Regular local rings: quotient by a parameter, domain, converse

Module `Hironaka.Algebra.Local.Regular`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a regular local ring (R, 𝔪) and x ∈ 𝔪 ∖ 𝔪², `IsRegularLocalRing.hironaka_quotient_span_singleton` proves that R/(x) is regular local and dim R/(x) + 1 = dim R. Exchanging x for one member of a minimal generating set of 𝔪 (`exists_span_insert_eq_maximalIdeal`) shows that the maximal ideal of R/(x) needs at least one generator fewer; with Krull's height bound for R/(x) and the bound dim R ≤ dim R/(x) + 1 this forces equality. No separate nonzerodivisor hypothesis is needed here.

The theorem `isDomain_of_isRegularLocalRing` uses induction on dimension. In positive dimension, choose x ∈ 𝔪 ∖ 𝔪² avoiding the finitely many minimal primes. The regular quotient is a domain by induction, so (x) is prime. A minimal prime P ⊆ (x) does not contain x, and therefore P = xP: writing y ∈ P as xz forces z ∈ P. Nakayama gives P = 0.

Conversely, `IsRegularLocalRing.of_quotient_span_singleton` assumes R Noetherian local, x ∈ 𝔪 a nonzerodivisor, and R/(x) regular local. The nonzerodivisor dimension formula and lifting a generating set together with x give regularity of R and the dimension drop.

That a regular local ring is a domain is also the low-priority instance `instIsDomainOfIsRegularLocalRing`. Smaller lemmas: a ring of finite Krull dimension has a natural-number dimension (`exists_ringKrullDim_eq_natCast`), a quotient of a local ring by an ideal inside 𝔪 is local, and a monomial ∏ aᵢ^kᵢ with all aᵢ ∈ J lies in J^(∑ kᵢ) (`prod_pow_mem_pow_sum`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Regular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `IsRegularLocalRing.quotient_span_singleton` is `IsRegularLocalRing.hironaka_quotient_span_singleton` here.
- The header comment of the file says where it was copied from and what was changed.
