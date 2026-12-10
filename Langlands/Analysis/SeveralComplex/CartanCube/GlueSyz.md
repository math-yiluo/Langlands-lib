# Gluing combinations across a cut

Module `Langlands.Analysis.SeveralComplex.CartanCube.GlueSyz`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

`E` is a complex normed space and `F : CSheaf (stdHol E)`.

## Results

- `inSpan_union`. Let `X', X'' ⊆ E` satisfy `CousinPair X' X''`, let `ν : Fin m → F.M U` and
  `s : F.M U`. If `InSpan F ν s X'`, `InSpan F ν s X''`, `HasGens (rel F ν) (X' ∪ X'')` and
  `HasSyz (rel F ν) (X' ∩ X'')`, then `InSpan F ν s (X' ∪ X'')`.
- `res_eq_sum_sub_rel`: correcting the coefficients of a combination of `ν` by a relation of `ν`
  does not change the combination.

## Proofs

Write `s = ∑ a'ᵢ νᵢ` near `X'` and `s = ∑ a''ᵢ νᵢ` near `X''`. Near `X' ∩ X''` the difference
`a' - a''` is a section of the relation sheaf `rel F ν`, hence, by `HasSyz` for the generators
`ρ` of the relation sheaf near `X' ∪ X''`, a combination `∑ bₗ ρₗ` near `X' ∩ X''`.
`CousinPair.sections` splits `b = b' - b''` with `b'` near `X'` and `b''` near `X''`. The
coefficient vectors `a' - ∑ b'ₗ ρₗ` and `a'' - ∑ b''ₗ ρₗ` agree near `X' ∩ X''` and glue to a
coefficient vector `c` over a neighbourhood `V' ⊔ V''` of `X' ∪ X''` (`CSheaf.exists_glue₂` for
`free (stdHol E) m`). Each of them still expresses `s` (`res_eq_sum_sub_rel`), so `s = ∑ cᵢ νᵢ`
holds near every point of `V' ⊔ V''`, hence on `V' ⊔ V''` (`CSheaf.ext_of_local`).
