# The unitary relative range on the absolute coordinates

`Langlands.Endoscopy.ClassicalTits.Unitary.RangeStatement` expresses the
based relative condition of AGIKMS §1.7, pp. 23–24, in the absolute type A
coordinates of `TitsUnitary`. It uses the signed antidiagonal splitting
of A.3, pp. 140–142.

In size $2n$ or $2n+1$, pair each of the first $n$ axes with its reflected
axis across the antidiagonal. `Paired b u a` requires an unsigned absolute
permutation $a$ commuting with reversal. For each initial axis, the signed
permutation $u$ on $n$ indices gives the output pair, and a flip selects
its reflected member. In odd dimension the unpaired middle axis is fixed
because it is the unique fixed point of reversal.

`Corresponds b B a` requires such a $u$ with `BC.Corresponds B u` of
`TitsBlocks`. This uses the index rule on paired axes, including the
reversal inside each flipped block and the fixed residual indices. No
symplectic or orthogonal group condition is imposed on a unitary element.

The statement asserts that each relative action between two standard levels
has a unique corresponding signed block map, each width-preserving signed
block map determines a unique corresponding absolute permutation, and all
corresponding permutations are relative. Thus the negative reversal used
for descent accounts for the block signs within an unsigned absolute
Weyl group.
