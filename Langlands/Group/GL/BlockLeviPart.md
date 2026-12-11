# Block coordinates of the reversed shape and the Levi part of a parabolic element

Let `B` be a block shape of `n` (an ordered composition of `n`).

* `BlockShape.coordinateBlock_reverse_rev`: the block containing the coordinate `x.rev` for
  the reversed shape `B.reverse` is the reverse of the block containing `x` for `B`;
  `coordinateBlock_reverse_rev_eq_iff` restates this as: `x.rev` and `y.rev` lie in the same
  block of `B.reverse` exactly when `x` and `y` lie in the same block of `B`. The proof
  computes block offsets (`blockOffset`, `blockOffset_reverse_add`).
* `BlockShape.leviPart`: for `g` in the standard block upper triangular parabolic of `B`,
  its block diagonal part. It is the Library's Levi projection of the parabolic followed by
  the block diagonal embedding, so it is a group homomorphism on the parabolic with values in
  the block diagonal Levi subgroup (`leviPart_mem_leviSubgroup`). `leviPart_apply` gives its
  entries: `(leviPart g) i j = g i j` when `i` and `j` lie in the same block, and `0`
  otherwise.

These are elementary facts about block matrices; they are used for the Iwasawa
decomposition of the standard Levi subgroups of unitary similitude groups.
