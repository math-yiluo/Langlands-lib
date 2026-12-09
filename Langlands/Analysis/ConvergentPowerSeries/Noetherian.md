# Rückert's basis theorem

The ring of convergent power series in finitely many complex variables is Noetherian:
`isNoetherianRing_fin` for `Fin n`, and an instance for every finite index type via renaming
(`renameHom`).

## Proof

Induction on the number of variables, as in the classical proof of the basis theorem. Let `I` be
an ideal in `n + 1` variables containing a nonzero `f`.

1. After a shear of coordinates (`exists_shear_regular`), `f` is regular of some order `a` in
   the last variable.
2. Weierstrass division by `f` (`exists_eq_sum_mul_add_of_regular`) writes each element of `I`
   as a multiple of `f` plus a remainder of degree `< a` in the last variable
   (`eq_sum_X_pow_mul_rename`).
3. These remainders form a submodule of a free module of rank `a` over the ring in `n`
   variables. That ring is Noetherian by the induction hypothesis, so the submodule is finitely
   generated (`fg_of_regular`).
