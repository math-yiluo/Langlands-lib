# The finite parameter of a quadratic CM plane

`CM.AuxiliaryField.LocalPair.parameter` is the class of the diagonal
Weil–Deligne representation of a pair from `ProductCMPair` at a finite
place. Its determinant on the whole source is the finite quadratic
character evaluated on `artin` of the Weil argument. The results use any
reciprocity candidate and describe induction from the inverse image of
the local norm group. Identifying that subgroup with the image of a given
map of Weil groups requires compatibility with the extension.

## The subgroup and the induced character

At a nonsplit place there is a unique place above it, of local degree two.
The local norm index theorem `ClassFieldTheory.Local.normSubgroup_index_eq_finrank`
and `AuxiliaryField.determinant_local_kernel` show that the kernel of the
finite determinant has index two. In particular the determinant is trivial
exactly in the split case. The subgroup `normWeil` is the inverse image
of this kernel under `artinHom`. It is open since the determinant is
continuous with values in the two signs. Its index in the nonsplit case
is two by surjectivity of the abelian coordinate.

In that case the two coordinates are distinct since one is the twist of
the other by the nontrivial determinant. Their restrictions agree on
`normWeil`. More precisely, given an element there, choose any upper field
element whose norm is its abelian coordinate. `LocalPair.restriction_apply`
identifies the value of the restriction with the value of the upper Hecke
component on this element. `LocalPair.induction` applies
`diagonalRep_induction` to obtain a linear isomorphism to the induced
function space intertwining every Weil element, with trivial Deligne action.

## Independence of choices

`LocalPair.reindex` matches any two pairs by a permutation. In the nonsplit
case the characters exhaust the same norm fibre without repetition. In the
split case the two enumerations of the upper places supply the permutation,
even when both characters are equal. Conjugating by the permutation matrix
gives `parameter_eq`, and `parameter_split` allows any specified enumeration
of the upper places in the split formula.
