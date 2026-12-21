# Levi geometry of the even orthogonal pinned representatives

The proof concerns `Even.GeometryStatement` in `TitsEven`, for the matrix
model and pinned lifts associated with AGIKMS §1.7. It derives the assertions
from the flag and matrix descriptions in the Library.

## Recognizing a Levi

The negative cut labels give the exponents of the unsigned level. Evaluation
at $2$ distinguishes all integer exponents in characteristic zero. Hence a
matrix preserves the cut blocks exactly when it commutes with that diagonal.
The wing basis commutes with the diagonal for a flag without a wing. In the
wing case changing from the chosen root to its negative interchanges the two
middle coordinates, giving the turned level. Transporting the centralizer
criterion gives `mem_level` and its entrywise form `mem_iff`. `read_form`
transports the form equation to the same split coordinates. The raw levels
are dominant, and the last sign change preserves the positive roots of type
D. In the nonsplit case the last level is zero.

## Realizing the split center

The Levi roots test equality at equal levels and opposite values at opposite
levels on distinct indices. Thus a split central cocharacter is constant in
exponent on each possible nonzero matrix entry, with one subtlety. A pair
of opposite coordinates of the same index can have equal level only at zero.
A second zero index forces both cocharacter entries to vanish by the two root
tests. In the nonsplit case the last entry vanishes by invariance. For a lone
zero in the split case, adjoining a wing gives the same Levi by flag
comparison. The additional block condition excludes the entry in question.
This proves commutation with every Levi point (`central_diag`).

Descend each value of the diagonal by `diag_point`. It belongs to the Levi
by `mem_level`. Injectivity and multiplicativity of the frame give a group
homomorphism from the ground field units. Commutation gives centrality,
including at $-1$.

## Exhausting the split center

Given a represented cocharacter $x$, evaluate at $2$. Its diagonal comes
from a rational point and has rational entries. If $d$ is nonsquare,
`must_commute` in `TitsEvenGeometry` forces this diagonal to commute with
the middle swap. Injectivity of the diagonal evaluation makes $x$ fixed by
the last sign change. If $d$ is square the Galois action is trivial.

Consider an even signed permutation fixing the level and, in the nonsplit
case, fixing the last index as a permutation. Its lift descends by
`matrix_point` and belongs to the Levi by `mem_level`. Centrality at $2$
forces this lift to commute with the diagonal of $x$. By `lift_diag` and
injectivity, the signed permutation fixes $x$. To obtain the root tests,
interchange distinct indices of equal nonzero level, and interchange and
negate both for opposite nonzero levels. These interchanges avoid the last
index in the nonsplit case. For two zero levels we can negate both without
moving either index, forcing both entries of $x$ to vanish. `tests_of_fixed`
implements these cases, and `tests_iff` converts them to the required
orthogonality to the positive Levi coroots.

## Transport

Let $a$ be an allowed relative signed permutation from $s$ to $t$. If $d$ is
nonsquare, evaluate the intertwining of the Galois actions on the all-ones
vector at the image of the last index. The signs disagree unless the
permutation fixes that index. The even parity required by `Allows` now gives
a rational point with precisely the pinned matrix by `matrix_point`.

Write $y_s,y_t$ for the two levels. The image of the first positive Levi
coroot system is the second. Orthogonality of the signed action and
intertwining of the Galois actions therefore place $a^{-1}y_t$ in the first
split center and $a y_s$ in the second. The lift conjugates a diagonal for
$x$ to that for $a x$. Hence an element of the first Levi commutes with the
diagonal for $a^{-1}y_t$ by `central_diag`, and its conjugate belongs to the
second Levi by `mem_level` at $y_t$. For the converse apply the same argument
to $a y_s$ and $y_s$. This proves `carries`. The connected part is the whole
group, both Levis have no outer extension, and even parity excludes the
outside component. These facts give the remaining clauses of `transport`.

The theorem `Langlands.Endoscopy.ClassicalTits.Even.geometry` combines
`realizes`, `exhausts` and `transport` for all flags and all the splitting
fields and roots in `GeometryStatement`.
