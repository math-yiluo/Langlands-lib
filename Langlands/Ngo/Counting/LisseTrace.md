# Lisse realizations of a common semisimplification

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.3, reduces a
comparison of graded local systems to trace identities at finite-field
points. This module implements the step for one pair of lisse
$\overline{\mathbb Q}_\ell$-sheaves, given a dense union of conjugacy
classes in the arithmetic fundamental group.

Fix monodromy `M` and a geometric base point `t` at which it gives an
equivalence, in the sense of `LisseMonodromy.IsEquivalenceAt`. The group
is the automorphism group of the finite étale fiber functor at `t`.
`monodromyAction` views the stalk with its monodromy action as a finite
dimensional representation. `LisseModel M t A B` means that this action
on $B$ is a continuous semisimple model for the action on $A$, with equal
characteristic polynomials at every group element. Thus the notion of
semisimplification here is expressed via monodromy.

`continuousAction_iff_coefficients` identifies continuity into the module
topology with continuity of all matrix coefficients. Evaluation against
a vector and covector is linear. In the reverse direction a finite basis
reduces the result to continuity of a matrix-valued map and continuity of
the inverse coordinate map. This lets the monodromy equivalence supply the
continuity required by `common_semisimpleModel_iff`.

`common_lisseModel_iff` applies that representation theorem and realizes the
common semisimple representation as a lisse sheaf by essential surjectivity.
The resulting intertwiner preserves semisimplicity and characteristic
polynomials. Conversely a common sheaf yields a common representation.
For `LisseModel.unique`, an equivalence of semisimple representations lifts
by fullness to a morphism of lisse sheaves, and bijectivity on the stalk
makes it an isomorphism. Applying the comparison to one sheaf twice and
taking all group elements proves existence of a model.

`regularMonodromy` uses `exists_lisseMonodromy` on a connected, regular,
quasi-compact, locally Noetherian scheme. It gives the required equivalence
at every base point with the specified algebraically closed field. Density
of the particular Frobenius classes is a separate geometric question.
