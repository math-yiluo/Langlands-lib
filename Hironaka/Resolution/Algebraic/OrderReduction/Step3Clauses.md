# Clauses (1)–(2) of order reduction for the globalised functor

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step3Clauses`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The file proves the clauses of [Kol07, Theorem 103] for the globalised order-reduction functor `functor n m bd` on `BOClass n m` over a field `k` of characteristic zero, built from boundary-clearing data `bd`.

## Main results

- `functor_seq_pullback_localCover`: along a local cover `g` (a coproduct of open immersions onto `T` from a triple of `localClass n m`), the pull-back of the value at `T` is the local functor's value on the cover.
- `functor_maxOrd_lt`: for `T` in `BOClass n m`, the maximal order of the weak transform of `I` at the last stage is `< m`. When `T` is empty the sequence is empty and the order is `0` (`maxOrd_eq_zero_of_isEmpty`), and `1 ≤ m` gives the bound.
- `functor_commutesWithSmoothSurjections` and `functor_commutesWithSmooth`: the functor commutes with smooth surjections, and with arbitrary smooth morphisms after empty blow-ups are erased; the second needs the hypothesis `hind` that every `bd m` is indifferent to empty boundary members.
- `functor_commutesWithBaseChange`: for `σ : k →+* L` with `L` of characteristic zero, the functors over `k` and `L` commute with change of fields.
- `exists_localCover_baseChange`: a local cover of `T` pulled back along a base-change projection `T' → T` is a local cover of `T'` that is itself a base change of the cover. It uses `isSmoothDivisor_comap_of_isPullback_specMap` and `isMaximalContact_comap_of_isPullback_specMap`: for `f` smooth, the inverse image along the projection of a base-change square over `Spec σ` of a smooth divisor is a smooth divisor, and of a hypersurface of maximal contact is one for the pulled-back ideal.

## Proofs

Each clause pulls a local cover of `T` back to the source (`exists_localCover_pullback`, or `exists_localCover_baseChange`), identifies both sides on the pulled-back cover through `functor_seq_pullback_localCover`, and concludes because pulling back along a surjective flat morphism is injective on blow-up sequences. On the pieces the identities are `localFunctor_commutesWithSmoothSurjections`, `maxContactCase_eraseEmpty_pullback` (with erasure moved through the flat pull-back) and `maxContactCase_baseChange`. Clause (1) uses that the last-stage lift is surjective, that weak transforms commute with the pull-back, and that the maximal order does not drop under a surjective pull-back. Empty ambients are treated separately: every value is the empty sequence.

## References

[Kol07, Theorem 103, Theorem 105, 34.1, 34.2].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step3Clauses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
