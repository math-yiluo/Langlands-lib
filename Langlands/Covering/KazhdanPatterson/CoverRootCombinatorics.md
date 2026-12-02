# Same-block relations of the standard Levis of GL indexed by simple roots

Module `Langlands.Covering.KazhdanPatterson.CoverRootCombinatorics`, namespace
`Langlands.KazhdanPatterson`.

The standard Levi subgroups of \(\mathrm{GL}_r\) are indexed by sets
`I : Finset (Fin (r - 1))` of simple roots (`kpRootShape r I` in
`Langlands.Covering.KazhdanPatterson.CoverStandardFamily`); the simple root `k` sits between
the coordinates `k` and `k + 1`. This module describes the blocks of \(M_I\) by a relation on
coordinates and proves the permutation combinatorics behind the proof of
Bernstein–Zelevinsky 1977, Theorem 2.9 (i) ⇒ (iii), for \(\mathrm{GL}_r\): the count for a Levi
of semisimple corank one in a larger Levi (2.16 (1)) and the reduction of a Weyl element to a chain of
transpositions of two neighbouring blocks (2.16 (2), Lemma 2.17, and the remark after it).
It also translates membership in, and conjugation of, covered standard Levi subgroups by lifts
of permutation matrices into this relation.

## Source

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic
  groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472, 2.14 (2), 2.16 and 2.17, printed
  pp. 449–450 (PDF pp. 10–11), `bernstein-zelevinsky-1977-induced-i`. After Lemma 2.17,
  Bernstein and Zelevinsky identify the elementary maps for \(\mathrm{GL}_r\) with swaps of
  neighbouring blocks. Here the number of reversed coordinate pairs from different blocks
  strictly decreases at each swap.

## The same-block relation

- `RootSame I a b` for `a b : Fin r`: no simple root `i ∉ I` separates `a` and `b`, that is
  `∀ i ∉ I, (a.val ≤ i.val ↔ b.val ≤ i.val)`. It is an equivalence relation
  (`RootSame.refl`, `RootSame.symm`, `RootSame.trans`), increasing in `I` (`RootSame.mono`),
  and its classes are intervals (`RootSame.of_le_of_le`).
- `rootLow k`, `rootHigh k : Fin r` are the coordinates `k` and `k + 1` of the simple root `k`;
  `rootSame_rootLow_rootHigh_iff`: they are in the same block of \(M_I\) exactly when `k ∈ I`.
  Hence `eq_of_rootSame_iff`: a set of simple roots is determined by its relation.
- `exists_root_between`, `lt_of_not_rootSame`: two coordinates in different blocks are
  separated by a root `i ∉ I`, and the order of two different blocks can be read on any of
  their coordinates.
- `blockIndex_kpRootShape_eq_iff`: `RootSame I a b` is equality of the block indices
  `Geometric.blockIndex (kpRootShape r I)` (via `Geometric.blockIndex_eq_iff_cut_sides` and
  `kpRootShape_cuts`). Consequently `mem_blockWeyl_kpRootShape_iff`: a permutation `w` lies in
  the Weyl group `Geometric.blockWeyl (kpRootShape r I)` of \(M_I\) exactly when
  `∀ a, RootSame I (w a) a`.
- `rootSame_iff_insert`: for `c ∉ I`, the blocks of \(M_I\) are those of
  \(M_{I\cup\{c\}}\) cut once more at `c`.
- `finset_eq_of_closed_of_card_eq`: two finite subsets of a finite set `S`, closed downwards
  inside `S` for a total relation, with the same number of elements, are equal. It is the
  counting step used below for initial segments.

## The rank-one count

`rankOne_eq_of_lt_iff`: let `c ∉ I`, `L = insert c I`, and let `v`, `v'` be permutations in
the Weyl group of \(M_L\) carrying the blocks of \(M_I\) onto those of \(M_J\) and of
\(M_{J'}\) respectively (`∀ a b, RootSame J (v a) (v b) ↔ RootSame I a b`, and likewise for
`v'`, `J'`). If `v` and `v'` agree on whether they keep `c < c + 1` in order, then `J = J'` and
`∀ y, RootSame I (v⁻¹ y) (v'⁻¹ y)`, so `v⁻¹ v'` lies in the Weyl group of \(M_I\).

A permutation in the Weyl group of \(M_L\) preserves every block of \(M_L\). Outside the
block of \(M_L\) containing `c` the blocks of \(M_I\) and \(M_L\) coincide, so `v⁻¹ y` lies on
the same side of `c` as `y`. The block of \(M_L\) containing `c` is the union of the two blocks
of \(M_I\) meeting at `c`; inside it, the set of images under `v` of the coordinates `≤ c` is
an initial segment if `v` keeps `c`, `c + 1` in order and a final segment otherwise, with as
many elements as the block of \(M_I\) ending at `c` (`finset_eq_of_closed_of_card_eq`). So the
side of `c` on which `v⁻¹ y` lies is determined for every `y`, and with it the blocks of
\(M_J\) and the coset of `v` modulo the Weyl group of \(M_I\). In the notation of
Bernstein–Zelevinsky 2.14 (2), this bounds \(l(M)=\sum_{L'\sim M}|W(M,L')/W_M|\) inside
\(M_L\) by 2, the case treated in 2.16 (1).

## Adjacent swaps and the descent count

Fix `w` carrying the blocks of \(M_I\) onto those of \(M_J\). A *descent* of `w` is a root
`c ∉ I` with `w (c + 1) < w c`.

- `lt_of_noDescent`, `rootSame_of_noDescent`: if `w` has no descent, it keeps the order of
  coordinates in different blocks (induction on their distance), and then `J = I` and `w`
  lies in the Weyl group of \(M_I\). The sets of coordinates in earlier blocks, and in earlier
  blocks or the same block, are initial segments that `w` maps onto the corresponding sets
  for \(M_J\); counting (`finset_eq_of_closed_of_card_eq`) shows that they coincide.
- `exists_adjacentSwap`: for `c ∉ I` there are `I''` and a permutation `s` exchanging the
  block of \(M_I\) ending at `c` with the next block, keeping the positions inside each block
  and all other blocks in place. It is `B.blockPermutation τ` for `B = kpRootShape r I` and
  the transposition `τ` of the two block indices (module
  `Langlands.Representation.CuspidalSupport.BlockPermutation`), and `I''` is the set of roots
  of the permuted shape `B.permute τ`. Then `s` lies in the Weyl group of
  \(M_{I\cup\{c\}}\), carries the blocks of \(M_I\) onto those of \(M_{I''}\), reverses
  `c < c + 1`, and reverses the order of two coordinates in different blocks of \(M_I\) only
  when they lie in the two exchanged blocks. Membership in the Weyl group is checked root by
  root: for a root `i ∉ I ∪ {c}`, the coordinates `≤ i` form the same initial segment for
  `B` and for `B.permute τ` (`finset_eq_of_closed_of_card_eq`).
- `descentPairs I w`, `mem_descentPairs`: the pairs `a < b` of coordinates in different
  blocks of \(M_I\) with `w b < w a`.
- `card_descentPairs_mul_inv_lt`: at a descent `c`, `w s⁻¹` has fewer such pairs for
  \(M_{I''}\) than `w` has for \(M_I\): `s⁻¹` maps the reversed pairs of `w s⁻¹` injectively
  into those of `w`, and the pair `(c, c + 1)` is not in the image.
- `exists_descent_or_noDescent`, `subset_of_rootSame` (a permutation in the Weyl group of
  \(M_L\) carrying the blocks of \(M_I\), `I ⊆ L`, onto those of \(M_J\) has `J ⊆ L`), and
  `mem_of_descent` (a descent of a permutation in the Weyl group of \(M_K\) lies in `K`).

## Lifts of permutation matrices in the cover

For `σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)` over a field `F`, let
`g : σ.Extension` with `projection σ g = GeneralLinear.permutation r F w`.

- `mem_kpStandardLevi_iff_rootSame`: `g ∈ kpStandardLevi σ X` exactly when
  `∀ a, RootSame X (w a) a` (`CuspidalSupport.permutation_mem_levi_iff`).
- `conjugatesLevi_of_conj_mem_iff`, `rootSame_iff_of_conj_mem_iff`: if
  `∀ x, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I`, then the permutation
  matrix of `w` conjugates the standard Levi \(M_I\) onto \(M_J\)
  (`CuspidalSupport.ConjugatesLevi`; the projection to \(\mathrm{GL}_r(F)\) is surjective),
  so `∀ a b, RootSame J (w a) (w b) ↔ RootSame I a b`
  (`CuspidalSupport.blockIndex_eq_of_conjugatesLevi` and its converse).
- `conj_mem_iff_of_rootSame`: conversely, that relation gives
  `∀ x, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I`, by comparing the matrix
  entries of \(x\) and \(w^{-1}xw\) with `CuspidalSupport.levi_mem_iff`.
