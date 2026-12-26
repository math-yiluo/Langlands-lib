# A datum realized by a group isomorphic to `G*` is principal

The module `Langlands.Endoscopy.Global.PrincipalProof` proves
`Langlands.Endoscopy.Global.Realization.PrincipalStatement` (stated in
`Langlands.Endoscopy.Global.Principal`) as `Langlands.Endoscopy.Global.Realization.principal`.
Let `F` be a number field, `S : Setting F`, `D : S.Datum` and `R : Realization D`. If the group
`R.group.G` realizing the datum is isomorphic to the quasi-split inner form `G* = S.twist.star.G`,
then `D` is principal: its subgroup `𝒢'` is the whole L-group, equivalently its dual group `Ĝ'`
is all of `Ĝ` (`Setting.Datum.isPrincipal_iff_dual`). This is the classical observation that an
endoscopic group of `G` isomorphic to `G*` comes from the principal datum, because `Ĝ'` and `Ĝ`
then have the same dimension (J. Arthur, *A stable trace formula I. General expansions*, §4).

## A lemma on matrix groups

`Langlands.Group.MatrixGroupLieAlgebra.eq_of_le_of_finrank_eq`: let `H ≤ K` be polynomially defined
subgroups of `GL_n(ℂ)` with `K` connected, whose Lie algebras have the same dimension. Then
`H = K`. The Lie algebra of `H` is contained in that of `K` (`lieAlgebra_mono`), and equal
dimension forces equality (`Submodule.eq_of_le_of_finrank_eq`). A connected group is generated
by the exponentials of its Lie algebra (`le_of_forall_expUnit_mem`). These exponentials lie in
`H` (`expUnit_mem`), so `K ≤ H`.

## Proof of the theorem

1. By `Setting.Datum.isPrincipal_iff_dual`, `Realization.dual_eq` and `Setting.dual_eq_galois`,
   the goal is that the dual group `R.galoisL.dual` of the Galois form of the realization equals
   the dual group `S.galoisL.dual` of the Galois form of the L-group of `G*`.
2. `R.galoisL.dual ≤ S.galoisL.dual` by `Realization.dual_le`. Both groups are polynomially
   defined (`Langlands.Endoscopy.Data.isPolynomiallyDefined_dual`, from the algebraicity fields of
   the dual models `R.dualModel` and `S.dualModel`). `S.galoisL.dual` is connected by the field
   `connected` of the matrix L-group.
3. `S.dualModel` is a dual model of `G*`, `R.dualModel` is a dual model of `R.group.G`, both
   groups are connected reductive, and `G* ≅ R.group.G`. So
   `Langlands.Stabilization.Elliptic.DualModel.finrank_lieAlgebra_dual_eq_of_iso` gives Lie
   algebras of the same dimension.
4. `eq_of_le_of_finrank_eq` concludes.
