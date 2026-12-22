# Assembling nonstandard transfer

`Langlands.Endoscopy.Nonstandard.tripleAssembly` proves
`TripleAssemblyStatement`: if `TripleSumTransferStatement`,
`TripleMatchedFamiliesStatement` and `StableFamilyConvergesStatement` hold,
then `TripleTransferStatement` holds.

Proof. Fix a triple `T` and ambient Haar measures `dg`, `dh`. For a test `f`,
`TripleSumTransferStatement` gives `h` with `SumsMatch`. At each regular point
`X` with nonempty classes, `TripleMatchedFamiliesStatement` gives the matched
families required by the first clause of `LeviTriple.Matches`. For any matched
families `D` and `E`, `StableFamilyConvergesStatement` gives convergence of
`f` over `D` (at the regular point `X`) and of `h` over `E` (at `T.lieMap X`,
which is regular by `LeviTriple.toralRegular_lieMap_iff`), and `SumsMatch`
gives `D.sum f = E.sum h`. The direction from `h` to `f` is the same.

`LeviTriple.toralRegular_lieMap_iff` shows that `ToralRegular X ↔
ToralRegular (T.lieMap X)`. `T.lieMap` is `toralTransport` of the isogeny
`T.j`. `exists_matching_lines` gives a bijection of roots matching root lines,
and `toralTransport_zero_iff` shows that a root vanishes on `X` exactly when the
matched root vanishes on the transported point.
