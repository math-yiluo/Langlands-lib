# Truncation of a blow-up sequence

Module `Hironaka.Scheme.BlowUpSequence.Truncate`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The prefix `take` retains the first k blow-ups, or the whole sequence if its length is at most k. The theorem `length_take` gives length min(k, length S), and `pushforward_take` commutes this construction with pushforward along a closed immersion. All are proved by induction on the sequence and the cutoff.

For indices within the prefix, `stage_take_mk` identifies the two ambient schemes. The lemmas `center_take_heq_mk`, `stageMap_take_heq_mk` and the marked, weak, strict and family-transform analogues identify the center, maps and transforms there. These are heterogeneous equalities because the objects are typed by their ambient stage; companion lemmas transport orders and map evaluations along the scheme equalities.

A smooth sequence has smooth prefixes by `isSmooth_take`. For `isOrderGeSeq_take_of_forall_lt`, smoothness of the sequence and the SNC and order-at-least-m clauses at the centers before the cutoff suffice, regardless of the later centers' order or SNC condition. This yields `isOrderGeSeq_take` by restriction from the corresponding condition on the full sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Truncate.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
