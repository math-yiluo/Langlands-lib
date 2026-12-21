# The block chart and the residual orthogonal action

The module proves `block_conj` using the rational block coordinates of
`Tempered.EvenSignedLift` and `gl_intertwine` from `TitsEvenActionBlocks`.
In the order consisting of the paired GL cells followed by the residual
orthogonal coordinates, the rational chart matrix is block diagonal with
blocks `diag x` and the matrix of $h$. This follows by reading `pull_block`
in the basis used to define `joined`. In the same order `glPart` has the
identical first block and an identity second block, as `coord_order` and
`gl_entry` show by matching cells with the split Levi coordinates.

Subtracting `glPart` therefore leaves a matrix supported on the middle
interval, with entries given by $h-1$ there. The property `AtTail` records
both facts. This difference depends only on the last cut and $h$, so the
source and target differences agree after transport along the equality of
last cuts. On their support the permutation fixes the coordinates and
`BC.coeff_fixed_tail` gives the same scalar on every column. This proves
commutation with the difference, extending the GL intertwining identity
to all residual elements.

Finally `component_joined` identifies the rational component representative
with the identity on the paired cells and the same component representative
on the residual space. Multiplication of the two block diagonal operators
then implements `evenResidualAction` there. Composing these two identities
proves the asserted conjugation by $E(z)N(a)$ for a permutation $a$ with
fixed residual axes.
