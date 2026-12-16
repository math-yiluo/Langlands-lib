# Transvections and commutators in the root subgroups of split SL

In `Langlands.GroupScheme.SpecialLinear`, let `n : Type` be a finite index type
with decidable equality and let `p : n` be the pivot of `diagonalTorus`. Over any
field `F : Type u`, `transvectionPoint F hxy r` is the point of the special
linear group on a test scheme `T` over `F` with matrix
\(t_{xy}(r)=1+rE_{xy}\), where `hxy` proves \(x\ne y\) and
\(r\in\Gamma(T,\mathcal O_T)\). The construction uses `pointsEquiv` and
Mathlib's determinant-one transvection. Pullback acts on the coefficient by
restriction of sections, by `pointsEquiv_comp_transvectionPoint`.

## Membership in the root subgroup

`transvectionPoint_mem_subgroup` puts this point in `RelativeRoot.subgroup`
for `diagonalTorus` and `rootChar p F x y`. Here the characters are the
weight differences from [SpecialLinearSimplyConnected](SpecialLinearSimplyConnected.md).
For a torus point with diagonal entries \(d_i\),
`pointsEquiv_rootChar` evaluates the character as \(d_x d_y^{-1}\) by
`splitTorus.pointsEquiv_characterLatticeEquiv_symm` and
`prod_zpow_weightCoord_sub`. This includes the case where one index is the pivot.
`torusUnits_conjugate_transvection` computes the conjugation action by clearing
the inverse diagonal and comparing matrix entries. The action multiplies the
coefficient by the same ratio.

On \(T\times\mathbb A^1\), take the transvection whose coefficient is the
product of the affine coordinate and the pullback of \(r\). Restricting along
the character now gives the whole torus orbit. Restricting along zero gives
the identity. These are the two requirements of the orbit extension definition
in [RootSubgroup](Rational/RootSubgroup.md). This argument applies also to
nonaffine and nonreduced tests.

## A nonidentity commutator

For three distinct indices, `transvection_commutator` proves over any
commutative ring that
\[
 t_{xy}(r)t_{yz}(s)t_{xy}(r)^{-1}t_{yz}(s)^{-1}=t_{xz}(rs).
\]
After clearing the inverses on the right, expansion by matrix units leaves
the term \(rsE_{xz}\) from \(E_{xy}E_{yz}=E_{xz}\), with the other cross
products zero. In `exists_root_commutator`, take both coefficients equal to
one. Membership for each of the three transvections follows from the orbit
calculation. The \((x,z)\) entry of the commutator equals one, so the point
differs from the identity whenever the global section ring is nontrivial.

This is an internal calculation for the split group. It supplies the absolute
root commutator used in the nonreduced example discussed under *Source issues*
in [ClosedRootSubsetStatements](Rational/ClosedRootSubsetStatements.md).
Passage to relative roots of a unitary group requires a separate comparison.
