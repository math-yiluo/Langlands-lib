# Whittaker functionals on images of intertwiners at a regular character

This file shows that the dimension of the space of Whittaker functionals on the image of a
nonzero intertwiner between genuine principal series depends only on the central characters of
the source and target data, when the source central character is regular. It uses Proposition I.2.2
of Kazhdan and Patterson (*Metaplectic forms*, Section I.2): at a regular central character the
intertwiners between two genuine principal series form a space of dimension at most one.

## Pullback of equivariant functionals

For an intertwiner \(f\), `Whittaker.functionalsComap f` pulls back \((N, \theta)\)-equivariant
functionals along \(f\).

- `functionalsComap_smul`: the pullback along \(a f\) is \(a\) times the pullback along \(f\).
- `functionalsComap_surjective_of_leftInverse`: if \(g \circ f = \mathrm{id}\), the pullback along
  \(f\) is surjective (the pullback along \(g\) is a section).

## Proportionality

`exists_smul_eq_of_ne_zero`: if the central character of \(P\) is regular (`IsKPRegular`), any two
nonzero intertwiners \(A, B\) from the principal series of \(P\) to that of \(R\) satisfy
\(A = aB\) with \(a \ne 0\). As in `ker_eq_of_ne_zero`, replace \(R\) by a datum \(R'\) on the inducing
subgroup of \(P\) with the central character of \(R\) (`exists_extension_isOpen_ker`), compose with
an isomorphism of principal series (`KPPrincipalSeriesCharacter.nonempty_principalSeries_iso`), and
use `KPPrincipalSeriesCharacter.rank_hom_principalSeries_le_one`: both composites are nonzero
multiples of one spanning intertwiner.

## The transfer

`rank_kpWhittakerFunctionals_intertwinerImage_eq_of_centralCharacter`: let \(P, P_0, Q, Q_0\) be
genuine principal series data with `P.centralCharacter = P₀.centralCharacter` and
`Q.centralCharacter = Q₀.centralCharacter`, the first regular. For nonzero intertwiners
\(I : V(P) \to V(Q)\) and \(I_0 : V(P_0) \to V(Q_0)\), the Whittaker functionals (for any
additive character) on the images of \(I\) and \(I_0\) form spaces of the same dimension.

Proof. Choose isomorphisms \(e_1 : V(P) \cong V(P_0)\) and \(e_2 : V(Q) \cong V(Q_0)\)
(`nonempty_principalSeries_iso`). Then \(A' = e_2 \circ I \circ e_1^{-1}\) is a nonzero intertwiner
\(V(P_0) \to V(Q_0)\), so \(A' = a I_0\) with \(a \ne 0\) by proportionality. By
`rank_whittaker_intertwinerImage`, the dimension of the Whittaker functionals on the image of an
intertwiner \(J\) is the rank of the pullback along \(J\). The pullback along \(A'\) is the pullback
along \(e_1^{-1}\) (injective, since \(e_1^{-1}\) is surjective) after the pullback along \(I\)
after the pullback along \(e_2\) (surjective, since \(e_2\) has a left inverse), so its rank is that
of the pullback along \(I\). The pullback along \(A' = aI_0\) has the same range as the pullback
along \(I_0\).

The file removes the product topology instance on the cover; statements fix the topology of the
local splitting data with `letI := D.topology`.
