# Step 1 of order reduction: properties of the tuned triple

Module `Hironaka.Resolution.Algebraic.OrderReduction.Tuned`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The tuned triple `T.tuned m hm` (for `1 ≤ m`) keeps the scheme and the boundary of `T = (X, I, E)` and replaces `I` by the maximal coefficient ideal `W_{s(m)}(I)`, where `s(m) = tuningParam m` (`tuned_X`, `tuned_I`, `tuned_E`, all by `rfl`; `hasDimLE_tuned`).

## Main results

Over a field of characteristic zero, for `max-ord I = m ≥ 1`:

- `maxOrd_tuned`: the tuned ideal has maximal order `s(m)`;
- `isDBalanced_tuned`, `isMCInvariant_tuned`: it is D-balanced and MC-invariant with respect to `s(m)`;
- `isOrderSeq_tuned_iff`: a smooth blow-up sequence is of order `m` for `T` iff it is of order `s(m)` for the tuned triple;
- `maxOrd_weakTransformSeq_lt_iff_tuned`: along a sequence of order `m` for `(X, I, E)`, the final transform of `W_{s(m)}(I)` has maximal order `< s(m)` iff that of `I` has maximal order `< m`. It compares pointwise orders at the last stage and uses `maxOrd_lt_iff_forall_ord_lt`: for a natural number `s ≥ 1`, a maximal order is `< s` iff every pointwise order is.

Tuning commutes with pull-back along a smooth morphism (`isPullbackOf_tuned`, no characteristic assumption) and with change of fields (`isBaseChangeOf_tuned`, `k` of characteristic zero), because the maximal coefficient ideal does.

The file also reads clause (1) of `BOData` pointwise and as `cosupp(I_r, m) = ∅` (`BOData.ord_weakTransformSeq_lt`, `BOData.cosupp_eq_empty`), unfolds the domain `BOClass n m` as `1 ≤ m`, `dim X ≤ n`, `max-ord I ≤ m` (`boClass_iff`), and proves `isOrderSeq_iff_of_ordAlongEq_iff`: the order conditions of [Kol07, Definition 66] for `(I, m)` and `(J, m')` with the same boundary are equivalent once their order clauses are equivalent stage by stage, the smoothness and normal-crossings clauses depending only on the centres.

## Proofs

The results on the tuned triple are the sheaf-level facts on `W` from the tuning files ([Kol07, Theorem 54.2, Corollary 101]) and the boundary-clearing file, applied at the relative dimension of `T`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Tuned.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
