# Signed extensions for a mixed block

`MixedSignedStatement` states the two forms of the signed extension used
in the inductive comparison of AGIKMS, Proposition 4.5.2 and Corollary
4.5.3 (arXiv:2410.13504v3, pp. 94–96). These are derived intermediate
assertions in the argument with the chosen general linear group models.
This file states them without proof.

Work over a $p$-adic field $F$ and extension $E$, with the lift, invariant
Whittaker character, continuous involutive field automorphism, self-dual
measure for the additive character, and full correspondence as in
`MixedNormalized`. The family $X$ has positive block dimensions and common
parity. The distinguished block has the form $\phi_0\boxtimes S_2$
specified by `MixedOperators.Shape`. Every other block is tempered.
The input `TerminalSign` is for the actual pinned complex of the Arthur
row of $X$ and the Arthur row `tgt` of the swapped family. Its scalar
$\beta$ is arbitrary subject to this detection condition.

Let `sub` be the row obtained by putting `diagonalA` of the distinguished
block in place of its swap. For the row $B$ of the swapped base $\phi_0$,
form the upper parabolic normalized induction
$$I_0=B|\det|^{-1/2}\times B|\det|^{1/2}.$$

* `MixedSignedSingleStatement` concerns just the distinguished block. It
  asserts existence of a nonsplit exact sequence from `sub` through $I_0$
  to `tgt`, equipped with `MixedOperators.Signed`.
* `MixedSignedFamilyStatement` assumes the remaining blocks have positive
  total rank. For their swapped row $P$ and the isolated diagonal row $Q$,
  the middle representation is $P\times I_0$. The inclusion must equal the
  composite of a representation isomorphism from `sub` to $P\times Q$
  with `pairMap` of an intertwiner $Q\to I_0$.

In both assertions the operator on the middle intertwines the pinned
twist. Its actions on the subrepresentation and quotient are the Arthur
operators multiplied respectively by `MixedCross.sign lift X` and $\beta$.
The normalized holomorphic families on these same models are the separate
subject of `MixedNormalized`. These assertions do not give a formula for
$\beta$.
