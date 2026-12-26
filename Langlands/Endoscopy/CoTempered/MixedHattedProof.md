# The same-type hatted auxiliary family of case (c)

The theorem `mixedHatted` proves `MixedHattedStatement` (module `Langlands.Endoscopy.CoTempered.MixedHatted`): the same-type hatted family of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, Lemma 7.6.2, in case (c) of Lemma 7.2.3, together with the presentations of the mixed block and of the smaller A-parameter used in the gamma expansion of case (c).

## Proof

After introducing the data, the four conclusions are assembled from two modules.

1. The presentation of `associatedArtinRep (diagonalA A)` on `initialStrings ({(C.ρ, C.d)} + {(C.ρ, C.d - 2)})` is `MixedHattedShapes.diagonal_shape`, applied with `2 ≤ C.d` (the field `StarChain.hd`) and the hypothesis that `A` is conjugate to $\rho_1\boxtimes S_{d-1}\boxtimes S_2$.
2. The presentation of `associatedArtinRep (swapRep A)` on `MixedGamma.mixedStrings C.ρ (C.d - 1)` is `MixedHattedShapes.swap_shape` for the positive number $(d-1)$; its value as a natural number is $d-1$ because $d\ge2$ (`Nat.toPNat'_coe`).
3. The presentation of the smaller A-parameter `ψ` on `initialStrings (MixedGamma.base C) + MixedGamma.mixedStrings C.ρ (C.d - 1)` is `MixedHattedShapes.arthur_shape` with $\varphi$ = `MixedGamma.base C`, the label `C.ρ` and the length $d-1$.
4. The hatted family and its diagonal weight strings, for every duality fixing `C.ρ` and `X.block`, are `MixedHattedFamily.exists_family` (module `Langlands.Endoscopy.CoTempered.MixedHattedFamily`).

The supporting modules are `Langlands.Endoscopy.Parameter.ArthurParity` (the parity of $S_n$), `Langlands.Endoscopy.CoTempered.MixedHattedShapes` (conclusions 1–3), `Langlands.Endoscopy.CoTempered.MixedHattedMembers` (parities, constituents and diagonal weights of single blocks) and `Langlands.Endoscopy.CoTempered.MixedHattedFamily` (conclusion 4).
