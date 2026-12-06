# Clause (3) of Lemma 102

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.ClauseThree`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple over a characteristic-zero field let τ be the closed immersion of Eʲ, and suppose I = `J.map τ` for an ideal sheaf J on Eʲ that is nonzero everywhere (so O_X/I = τ_*(O_{Eʲ}/J)). `Hironaka.BD.Zminus1_eq_top_of_eq_map` shows that the mark-one first centre is empty. At a selected generic point the ambient ideal stalk would be the maximal ideal, equal to the boundary ideal stalk. Restriction would then give a zero stalk of J, contradicting the hypothesis. `tuned_one` identifies tuning at mark one with the original triple.

`eq_pushforward_of_quotient` proves clause (3) of [Kol07, Lemma 102] in dimension at most n: the mark-one boundary-clearing sequence is the pushforward of B on the triple on Eʲ with ideal J and boundary obtained by restricting the other members and appending an empty member. B must be defined on triples of dimension at most n − 1 at the corresponding mark and commute with smooth surjections. At maximum order one the empty first centre gives a trivial blow-up, and the restricted triple is pulled back along that isomorphism. Commuting pushforward with pullback identifies the sequences once that first step is deleted. Below mark one, both I and J are unit ideals and both assignments are empty. The class condition max-ord I ≤ 1 is derived from I = `J.map τ` (`bdClass_one_of_eq_map`), and `hypersurfaceTriple_X`, `hypersurfaceTriple_I`, `hypersurfaceTriple_m` and `hypersurfaceTriple_E` unfold the triple on Eʲ.

Kollár's (E − Eʲ)|_{Eʲ} has no empty member; the appended unit ideal is the exceptional member of the trivial blow-up in this library's total-transform convention, so the boundary of the triple on Eʲ differs from Kollár's by that member.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/ClauseThree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
