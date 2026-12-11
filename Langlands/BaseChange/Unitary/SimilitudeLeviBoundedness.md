# The boundedness criterion for standard Levis of similitude groups

This module verifies the boundedness criterion `BoundedConjugatesInLevi` of
`LabesseLeviDescent` for the standard Levi subgroups of a similitude model. It
applies when the element `t` is a diagonal matrix of powers of a topologically
nilpotent scalar.

Two lemmas in a topological ring handle a single entry. Let `a` be a unit whose
powers tend to zero. If `a^{-k} c` stays in a fixed compact set for all `k`,
then `c = 0` (`eq_zero_of_inv_pow_mul_mem`). Otherwise the large powers of `a`
would carry the compact set into a neighbourhood of zero avoiding `c`.
`eq_zero_of_zpow_mul_mem` deduces that `c = 0` when both families
`u^{k d} c` and `u^{-k d} c` stay in compact sets for a nonzero exponent `d`.

For a similitude model `C` and a unit `π` of the coefficient ring,
`componentUnit π w` is the component of the scalar image of `π` in the factor
`w`. For exponents `e w i`, `uniformizerDiagonal π e` is the diagonal matrix whose
entry in the factor `w` and the row `i` is `π ^ e w i`. Conjugation by it
multiplies the entry `(i, j)` in the factor `w` by `π ^ (e w i - e w j)`
(`scalarDiagonal_conj_apply`).

`boundedConjugatesInLevi_of_scalarDiagonal` is the boundedness criterion behind
Labesse's Lemmas 1 and 2. Assume the scalar image of `π` is topologically
nilpotent in every factor, the exponents in each factor separate the blocks of
a standard Levi shape `P`, and the linear matrix of `t` is `uniformizerDiagonal π e`.
Then every element whose conjugates by all powers of `t` and of `t⁻¹` stay in one
compact set lies in the standard Levi `C.standardLevi P`. The entry maps are
continuous, so they carry that compact set to compact sets of the factor rings.
The two lemmas therefore make every entry vanish whose row and column lie in
different blocks.

`commute_of_scalarDiagonal` proves the converse condition used with it. If the
exponents are constant on the blocks, `t` commutes with every element of the
standard Levi.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed p. 521, proofs of
Lemmas 1 and 2. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
