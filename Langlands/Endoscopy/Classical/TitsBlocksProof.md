# Based signed permutations between two flags of type B or C

`Langlands.Endoscopy.ClassicalTits.BC.rangeStatement` proves
[`BC.RangeStatement`](TitsBlocks.md). For cuts $c,d$ in rank $n$, each
relative signed permutation of the axes has a unique width-preserving
signed block map. Each such block map determines a unique signed
permutation satisfying `BC.Corresponds`, and that permutation is relative.
The block map reads **source** blocks from **target** blocks, whereas the
permutation $p$ of the axes acts from source to target.

## Recovering the blocks

Write $L_i$ and $M_i$ for the two levels of [TitsSplitBC](TitsSplitBC.md).
By the cut labels of [SplitBCLeviProof](SplitBCLeviProof.md), $L_i$ is
positive and constant on each half-open interval $[c.\mathrm{start}(k),k)$,
with distinct values for distinct blocks. It is zero precisely for
$i\ge c.\mathrm{last}$. The same applies to $M$. These facts are
`Intervals.Inside.same_iff`, `Intervals.nonneg` and `Intervals.zero_iff`.

The Galois actions are trivial and both types allow all sign patterns.
Thus `Transport.relative_iff` reduces relativity to inclusion of the
positive Levi coroot systems under the signed map and its inverse.
Write $e_i\mapsto\epsilon_i e_{p(i)}$. A positive coroot pairs strictly
positively with $(n,n-1,\ldots,1)$ by `Coroot.height_pos` in
[TitsCentralLatticeProof](TitsCentralLatticeProof.md). A Levi coroot also
pairs to zero with the level.

* For $L_i=0$, apply both tests to the image of $e_i$ in type C or $2e_i$
  in type B. This forces $M_{p(i)}=0$ and $\epsilon_i=1$.
  Applying the inverse test identifies the two residual intervals exactly
  (`Transport.Maps.zero`, `Transport.residual_iff`).
* If $i<j$ and $L_i=L_j$, apply the tests to the image of $e_i-e_j$.
  The level condition gives $\epsilon_i M_{p(i)}=\epsilon_j M_{p(j)}$.
  Different signs would force both levels to vanish by nonnegativity, and
  then the inverse single-axis test would force both signs positive.
  Hence the signs agree. Strict positivity of the height now gives
  $p(i)<p(j)$ for positive sign and $p(j)<p(i)$ for negative sign
  (`Transport.ordered`). Applying the equal-level conclusion in both
  directions shows $L_i=L_j$ if and only if $M_{p(i)}=M_{p(j)}$.

For each target block, pull back its first axis. Its source block is the
whole preimage of the target block by the equal-level test. The blocks
are nonempty, disjoint and cover the nonresidual axes, so this defines a
bijection (`Transport.blocks`). Each pair of matched intervals has equal
length by counting its axes (`Intervals.length_eq`). The widths sum to
the last cut by disjoint union, so the last cuts agree.

Suppose $p$ carries $[l,r)$ onto $[u,v)$. The $i-l$ source axes preceding
$i$ in this block correspond to $[u,p(i))$ in increasing order or to
$[p(i)+1,v)$ in decreasing order. Counting gives

$$p(i)=u+(i-l)\quad\text{or}\quad p(i)=v-1-(i-l),$$

respectively (`Intervals.offset`). On the residual interval the order is
increasing and the endpoints coincide, so every residual axis is fixed.
Taking the sign at the first source axis of each block completes
`Transport.exists_blockMap`.

## Realization, uniqueness and the converse

`Coordinates.Step` records the required target axis and sign at one source
axis. The block formula lands in the designated target interval by equality
of widths. Membership in the source and target intervals is equivalent by
disjointness and the residual rule. The formula has a unique output on each
axis. Interchanging the cuts, inverting the block bijection and retaining
the sign of each matched pair reverses the formula (`Step.reverse`), since
reversing an offset twice restores it. Hence the chosen axis map is
injective and therefore a permutation of the finite set of axes. This
proves `Coordinates.unique_signed`. Conversely the preimage of each target
block's first axis determines its source block, and the flip at a source
axis determines the sign in $\mathbf Z/2$ (`Coordinates.unique_blockMap`).

Finally `Transport.maps_of_corresponds` checks the shapes in
`Coroot.positive_iff`. A positive Levi difference within a GL block maps
to a positive difference within the matched block, since reversing the
order compensates for negation. A Levi sum, a doubled axis or a single
axis is supported on residual axes by nonnegativity of the levels.
These coroots and the residual differences are fixed. The same reasoning
applies to the inverse by `Coordinates.inverse`, giving equality of the
positive Levi systems. The argument also covers empty flags, singleton
blocks and an empty residual interval.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7, pp. 23–24 and Appendix A.3, pp. 140–141. The Borel-pair condition
on $w_T$ motivates the positive Levi systems. The terminal simple roots
$2e_n$ for $\mathrm{Sp}_{2n}$ and $e_n$ for $\mathrm{SO}_{2n+1}$ give
terminal coroots $e_n$ and $2e_n$ respectively. The proof derives the
classification on the coordinate lattice. Rational group transporters and
the matrix action on GL factors are separate questions.
