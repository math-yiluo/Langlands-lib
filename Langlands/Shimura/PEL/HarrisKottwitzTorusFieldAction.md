# The signed permutation action on the dual torus of a unitary field

Take a quadratic field over the base field and a finite extension whose
automorphisms lift the quadratic automorphisms compatibly. An absolute
Galois element translates an embedding by postcomposition and by inverse
precomposition with the lifted quadratic automorphism. The two
compositions preserve linearity over the quadratic field.

The split dual torus has one coordinate for each embedding. The action
permutes these coordinates and acts on their values by the quadratic
character. Scalar tuples inherit the quadratic action. Over the quadratic
field, the lift is the identity and the formula is the ordinary
permutation of the embedding coordinates.

## The finite Galois bound

From here on the base `K` is a number field. A finite Galois extension of `K`
inside the algebraic closure that contains the quadratic field and the images
of all the embeddings has an open fixing subgroup, on which the coordinate
action is trivial (`isLocallyConstant_dualTorusFieldAction`).

Such a bound exists for a compatible finite tower `K ⊂ F ⊂ P`, with `F` the
quadratic field and `P` finite over `K`, once one `F`-embedding `η` of `P` into
the algebraic closure of `K` is chosen. Since `K` has characteristic zero, the
image of `η` is a finite separable extension of `K`, and its normal closure over
`K` is finite Galois. Normality forces this closure to contain the images of
all the other embeddings, which are conjugate to the image of `η`. Separability
is needed here: over a base of positive characteristic, a purely inseparable
image lies in no finite Galois extension.

## Vanishing modulo scalars

`mem_range_dualTorusScalar_of_isLocallyLiftableFieldAction` assumes, in
addition, that `F` is finite over `K` and `P` separable over `F`. Its hypothesis
`IsLocallyLiftableDualTorusClass` says that the class of `t` modulo scalars is
fixed by the whole absolute Galois group, and that for every finite place `v` of
`K` and every embedding of the algebraic closure into an algebraic closure of
the completion `K_v`, some scalar correction of `t` is fixed by the
decomposition group. The theorem concludes that `t` itself is a scalar tuple.
The proof uses the finite Galois bound and the scalar and permutation action
formulas to apply `mem_range_dualTorusScalar_of_isLocallyLiftable`.

## Source

These are the signed permutation coordinates for the maximal subfield torus
used in Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §2, Lemma 2, printed p. 658, in
the number-field setting of §1, printed p. 654.
