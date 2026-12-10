# Gluing generators across a cut

Module `Langlands.Analysis.SeveralComplex.CartanCube.GlueGens`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

`E` is a complex normed space and `F : CSheaf (stdHol E)` a sheaf of modules over the
holomorphic functions (modules `HolSheaf`, `StdHol`).

## Results

- `hasGens_union`. Let `X', X'' ⊆ E` satisfy `CousinPair X' X''` and `SplitPair X' X''`. If
  `HasGens F X'`, `HasGens F X''` and `HasSyz F (X' ∩ X'')`, then `HasGens F (X' ∪ X'')`.
- `glue_gens_core`, the gluing step for two generating families `s' : ι → F.M U₁` near `X'` and
  `s'' : ι → F.M U₂` near `X''` with the same finite nonempty index type, related over an open
  `W ⊇ X' ∩ X''` by `s'' = s' A` and `s' = s'' B`: there are an open `U ⊇ X' ∪ X''` and a
  generating family `τ : ι ⊕ ι → F.M U`.
- Auxiliary: `Generates.of_comp` (a family generates if a subfamily does), `CSheaf.resT_sumElim`,
  `CSheaf.resT_zero`, and compatibility of algebra maps with matrix operations
  (`map_resAlg_map_resAlg`, `algHom_map_mul`, `algHom_map_one`, `algHom_map_zero`,
  `algHom_map_add`, `algHom_map_sub`, `algHom_map_neg`).

## Proofs

Cartan's gluing of generators (H. Cartan, Séminaire Cartan 1951/52, exposé XIX, §2,
pp. 19-5–19-8; Gunning–Rossi, *Analytic functions of several complex variables*, §VI.E–F, follow
a related route via matrix splitting and amalgamation of syzygies). In `hasGens_union`, pad the
two
generating families with zero sections so that both are indexed by
`Unit ⊕ (Fin n' ⊕ Fin n'')`; by `HasSyz F (X' ∩ X'')` (in the form `HasSyz.tuple`) each family is
a combination of the other near `X' ∩ X''`, which gives `A` and `B`. In `glue_gens_core`,
`SplitPair.sections` gives `B''` near `X''` and invertible `E'` near `X'`, `E''` near `X''` with
`1 + A (B'' - B) = E' E''`, and `CousinPair.matrices` splits `E'⁻¹ A = Y' - Y''`. With the block
matrices `C' = [[E', E' Y'], [0, 1]]` and `C'' = [[E'', -Y''], [0, 1]]` one has
`C' C'' = [[1 + A (B'' - B), A], [0, 1]]`, which carries `σ' = (s', 0)` to
`σ'' = (s'' B'', s'')` near `X' ∩ X''` (`tupMul_sumElim_fromBlocks`). So `σ' C'` near `X'` and
`σ'' C''⁻¹` near `X''` agree near `X' ∩ X''` and glue (`exists_glueT₂`); both generate because
`C'` and `C''` are invertible (`Generates.of_comb`), so the glued family generates
(`Generates.of_sup`).
