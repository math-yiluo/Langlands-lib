# Relative signed permutations of type D attached to signed block maps

This module holds the combinatorial part of the type D action on Levi charts
(the setting of AGIKMS §§1.7 and D.2). It relates the type D correspondence
`Corresponds B z a` of `TitsEvenAction` to the type B/C correspondence
`BC.Corresponds` of `TitsBlocks`. From this it reads off the parity of the
sign changes of `a`. It also constructs, for every signed block map of a
standard flag to itself, a signed permutation that is relative for the Levi
`level s r` of `TitsEven`. The argument uses signed permutations of the
axes $1,\dots,m+1$ and the coroot lattice.

## The sign change of the last axis

`changeLast z a`, defined in `TitsEvenActionMatrix`, composes `a` with `swapLast`, the sign change of the last
axis, when `z ≠ 0` and leaves `a` unchanged when `z = 0`. Because `swapLast`
is an involution (`swapLast_comp_swapLast`), `changeLast z` is an involution
(`changeLast_changeLast`). It does not change the underlying permutation
(`changeLast_perm`). It changes the sign at `i` exactly when `a` sends `i` to
the last axis and `z ≠ 0` (`changeLast_flip`). `perm_ne_last` says that if `a`
fixes every axis from `L < n` on, then no axis before `L` goes to the last
axis.

## Type D and type B/C correspondences

`Corresponds B z a` asks that `a` move the GL blocks as `B` prescribes, fix
the residual axes from `c.last` on, and change the sign of the last residual
axis exactly when `z ≠ 0`. A nonzero `z` requires a residual axis. Removing
that sign change gives a type B/C correspondence (`bc_of_corresponds`), and
adding it to a type B/C correspondence gives a type D one
(`corresponds_of_bc`). Both proofs check the two conditions axis by axis. On
an axis of a GL block, `perm_ne_last` shows that `changeLast` changes no sign,
because that axis lies before `c.last` and `a` fixes the residual axes. On a
residual axis, `changeLast_flip` shows that the sign changes exactly when the
axis is the last one and `z ≠ 0`.

`bc_parity` shows that the set of sign changes of a type B/C correspondence
for `B` is the disjoint union, over the target blocks `j` with `B.sign j ≠ 0`,
of the source intervals `BC.Intervals.span` of the blocks `B.perm j`. Its
cardinality mod 2 is therefore $\sum_j \mathrm{sign}(j)\cdot\mathrm{width}(j)$,
which is `BlockMap.parity B`. The interval of a residual axis contributes
nothing, because the correspondence fixes residual axes without a sign change.
Disjointness comes from `BC.Intervals.Inside.unique`, and the interval sizes
from `BC.Intervals.card_span` and `B.size`.

For cuts on `m + 1` axes, `parity_succ` combines the count with
`changeLast_parity` to show that the number of sign changes in a type D
correspondence `Corresponds B z a` is `B.parity + z` modulo two. For a
block map `B` between cuts on `m` axes, `widen B` from `TitsEvenActionCharts`
is the same block map between the widened cuts on `m + 1` axes.

- `decompose` takes `b = changeLast z a` and proves both
  `BC.Corresponds (widen B) b` and `a = changeLast z b`.
- `block_parity` gives `(a.flips.card : ZMod 2) = B.parity + z`.
- `wing_parity` gives `(a.flips.card : ZMod 2) = B.parity` for a map
  between completed cuts with `z = 0`.

## Transport of positive Levi coroots

A Levi of type D is given by a level, a Galois action and its positive
coroots, which are the positive type D coroots orthogonal to the level.
`relative_of_bc` shows that a type B/C relative signed permutation for
`BC.level .sp c` is relative for every type D Levi `L` with the same level,
provided it commutes with the Galois action of `L`. The proof first uses
`positive_even_sub` to view each positive type D coroot as a positive type C
coroot. Relativity for the type C Levi then puts its image among the positive
Levi coroots. By `Coroot.act_sign` the image is a positive or a negative
type D coroot, and it cannot be negative (`Coroot.neg_not_pos`). So the
positive Levi coroots map injectively into themselves, and a cardinality
argument gives equality.

`relative_swapLast` shows that composing with `swapLast` keeps a relative
permutation relative, when the last axis has level zero and `swapLast`
commutes with the Galois action. The reason is that `swapLast` permutes the
positive type D coroots by `swapLast_mem_positive` (it exchanges
$e_i - e_{m+1}$ and $e_i + e_{m+1}$) and fixes the level, and it is
self-adjoint for the dot product (`dot_swapLast`). `act_swapLast` shows that
`swapLast` commutes with every signed permutation fixing the last axis, and
`relative_of_pos` moves relativity between Levis with the same positive
coroots and Galois action.

`dot_iff` compares two levels `l` and `l₀`. Suppose `l₀` is nonnegative,
positive before the last axis and zero on the last axis, while
`l = l₀ + 1` before the last axis and `l = ±1` on it. Then a positive type D
coroot is orthogonal to `l` exactly when it is orthogonal to `l₀`. This
follows by checking the coroots $e_i \mp e_j$ with an `omega` computation.

## Levels of standard flags

`cutLabel_widen` and `cutLabel_finish` compute the labels of the widened and
completed cuts on the first `m + 1` axes. The two labels are
$|\{e \in c.\mathrm{ends} : e \le i\}| - |c.\mathrm{ends}|$,
and the same quantity minus one. Hence the level of `BC.level .sp c.finish` is that of
`BC.level .sp c.widen` plus one (`level_finish`). `level_none` and
`level_some` express the level of `level s r` for a flag without and with a
wing. `galois_perm`, `galois_comm` and `galois_swapLast` show that the Galois
action of `level s r` is the identity or `swapLast`, so that it commutes with
every signed permutation fixing the last axis. `pos_wing` uses `dot_iff` to
show that a wing after the last cut `m` does not change the positive Levi
coroots.

## Existence

`block_exists` treats a flag `s` without wing, or with a wing after the last
cut `m`, a value `r : K` and a signed block permutation `D` of the GL blocks
of `s`. It produces a signed permutation `a` with
`Corresponds (BlockMap.ofSelf D) D.parity a` that is relative for
`level s r`. The proof takes the type B/C correspondence `b` for
`widen (BlockMap.ofSelf D)` from `BC.Coordinates.unique_signed` and sets
`a = changeLast D.parity b`. The relativity of `b` for the type C Levi
(`BC.Corresponds.relative`) becomes relativity for the type D Levi without
wing through `relative_of_bc`, `level_none` and `galois_comm`. When the
parity is nonzero, `relative_swapLast` adds the sign change because the last axis is
residual and has level zero (`BC.Intervals.residual`). When there is a
wing, `pos_wing` and `relative_of_pos` transfer the result.

`wing_exists` treats a flag with wing `w`, where `2 ≠ 0` in `K` and
`algebraMap F K w = r`. For a signed block permutation `D` of the completed
cuts it produces `a` with `Corresponds (BlockMap.ofSelf D) 0 a` that is
relative for `level ⟨c, some w⟩ r`. The flag cannot be turned since `w = -w` in `K`
would force $2r = 0$, hence $r = 0$ and `w = 0`, which
`EvenOrthogonal.MatrixModel.wing_ne_zero` excludes. Hence the level equals
that of `BC.level .sp c.finish`. Since `w ^ 2 = d`, `d` is a square and the
Galois action is the identity, so `relative_of_bc` applies to the type B/C
correspondence of `BlockMap.ofSelf D` itself.
