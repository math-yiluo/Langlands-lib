# Signed transport of GL blocks between flags

`Langlands.Endoscopy.ClassicalTits.BlockMap c d` extends the convention of
`Tempered.SignedBlocks` to two flags. For each target block $j$ it reads a
source block $p(j)$ of the same width and has a sign in $\mathbf Z/2$.
The map $p$ is a bijection. `ofSelf` and `toSelf` use the same data for a
single flag. `parity` is the sum of widths of blocks with nonzero sign,
modulo two.

`read` identifies the two standard bases by order. For a field involution
$\sigma$, `act` reads each input block and applies `glTwist` there if the
sign is nonzero. This is inverse transpose with coefficient action by
$\sigma$ and the pinned signed antidiagonal of `GLTwist`.

## Relative range in types B and C

The combinatorics come from the based representative of AGIKMS §1.7,
pp. 23–24, and the coordinate roots of A.3, pp. 140–142. On a source block
read by $j$, write $u$ for a zero-based offset. `position` returns the target
index at offset $u$ from the left end for zero sign, or at offset $u$ from
the right end for nonzero sign. `Matches` requires this index formula and
the corresponding sign change on each source coordinate of those blocks.
Reversing the block under a sign change is what keeps successive differences
positive. This definition only tests indices present in the absolute lattice.

`BC.Corresponds` takes two flags in the same rank $n$, requires equal last
cut, imposes `Matches` on the first axes, and requires every remaining axis to
be fixed without a sign change. The positive coroots on those remaining axes
include the single-axis coroots, of length two or one in the coordinate basis.

`BC.RangeStatement` asserts that every relative map for the levels of
`TitsSplitBC` has a unique such block description, that every width-preserving
signed block map has a unique corresponding signed permutation of the axes,
and that any corresponding permutation is relative. These are assertions
about the exact based action on the lattice. `BlockMap.act` defines the
intended matrix action separately.
