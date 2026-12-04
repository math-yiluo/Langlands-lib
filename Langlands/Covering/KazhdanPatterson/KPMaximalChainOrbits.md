# The chain of Borel–maximal-parabolic double cosets in a covered Levi

The module `Langlands.Covering.KazhdanPatterson.KPMaximalChainOrbits` studies, for a
central cover \(\widetilde G\) of \(\mathrm{GL}_r(F)\) by \(\mu_n(F)\) with \(n\ne0\) in
\(F\) and the topology of a local splitting \(D\), a set \(L\) of simple roots and a root \(t_0\in L\) that is the
last root of its \(L\)-block (hypothesis `hlast`: the root \(t_0+1\) is not in \(L\)).
Put \(J=L\setminus\{t_0\}\) and \(k=\) `rootHigh t₀`, the last coordinate of that block.
Inside the covered Levi \(\widetilde M_L\), the double cosets
\(\widetilde B_L\backslash\widetilde M_L/\widetilde P_J\) (with \(\widetilde B_L\) and
\(\widetilde P_J\) the covered standard Borel and parabolic intersected with
\(\widetilde M_L\)) form a chain indexed by the coordinates of the \(L\)-block of \(k\).

## Combinatorics

- `eq_rootHigh_of_kpBlock_erase_eq`, `kpBlock_erase_eq_iff`: the \(J\)-block of \(k\)
  is \(\{k\}\), and two coordinates lie in one \(J\)-block exactly when they lie in one
  \(L\)-block and either both or neither equal \(k\).
- `eq_of_kpBlock_erase_monotone`: two permutations preserving the \(L\)-blocks,
  increasing on the \(J\)-blocks and agreeing at \(k\) are equal (it is applied to the
  inverses of minimal representatives). The proof takes the
  least coordinate where they differ and compares images inside its \(J\)-block.
- `kpLeviMinimalReps_erase_injective`: a permutation \(w\) in `KPLeviMinimalReps ∅ J L`
  is determined by \(w^{-1}(k)\). These are the minimal representatives of
  \(W_J\backslash W_L/W_\varnothing\): \(w\) preserves the \(L\)-blocks and \(w^{-1}\) is
  increasing on the \(J\)-blocks. `kpBlock_inv_apply_eq`: the inverse of a block permutation preserves
  the blocks.

## Row prefixes of inverse matrices

`RowPrefix k c` is the set of invertible matrices \(g\) whose inverse has a nonzero
entry in row \(k\) before column \(c\).

- `mul_mem_rowPrefix_iff`: left multiplication by an upper triangular matrix
  preserves these sets (`rowPrefix_zero_mul_upper`, `upper_of_mem_kpParabolic_empty`).
- `mul_mem_rowPrefix_iff_of_row`, `row_eq_zero_of_mem_parabolic_erase`,
  `mul_mem_rowPrefix_iff_of_mem_parabolic_erase`: right multiplication by an element
  of \(P_J\cap M_L\) preserves them, since row \(k\) of its inverse vanishes off the
  diagonal (lower blocks vanish in \(P_J\); later coordinates lie in other
  \(L\)-blocks).
- `permutation_inv_mem_rowPrefix_iff`: \((\mathrm{perm}\,w)^{-1}\in\) `RowPrefix k c`
  iff \(w^{-1}(k)<c\).
- `exists_ne_zero_row`, `mul_mem_rowPrefix_of_two_rows`,
  `permutation_inv_inv_apply_ne_zero_iff`, `row_eq_zero_of_mem_parabolic_singleton`:
  if row \(k\) of \(q^{-1}\) is supported on the two coordinates of \(t_0\) (as for
  \(q\in P_{\{t_0\}}\cap M_L\)) and rows \(k-1\) and \(k\) of \(g^{-1}\) have their unique
  nonzero entries at \(p+1\) and \(p\), respectively, then row \(k\) of \((gq)^{-1}\) has a
  nonzero entry before column \(p+2\) and vanishes before column \(p\), that is, \(gq\) lies
  in `RowPrefix k (p+2)` and not in `RowPrefix k p`.

## The cover

- `chainPrefix c` is the image in \(\widetilde B_L\backslash\widetilde M_L\) of the
  elements whose projection lies in `RowPrefix k c`; membership of a class is
  membership of any representative (`quotientMap_mem_chainPrefix_iff`), and the set is
  open for the topology of \(D\) (`isOpen_chainPrefix`).
- `mem_chainPrefix_iff_of_mem_cosetOrbit`: the orbit of the inverse lift of a minimal
  representative \(w\) lies in `chainPrefix c` exactly when \(w^{-1}(k)<c\).
- `exists_kpLevi_chainOrderedDoubleCosets`: there is an ordered orbit cover
  (`Geometric.OrderedDoubleCosets`) of \(\widetilde B_L\backslash\widetilde M_L\) by
  \(\widetilde P_J\)-orbits. Its representative field stores the lift `kpLeviRepresentative`
  of a minimal representative \(e_i\), and the corresponding point of the left quotient is
  the class of the inverse of that lift (`Geometric.cosetOrbit`). The cover is such the union of the first \(i\) orbits is `chainPrefix` of the
  position \(e_i^{-1}(k)\), and consecutive orbits have consecutive positions. It
  reorders the cover of `exists_kpLevi_orderedDoubleCosets` by position, using the
  injectivity above and the fact that every coordinate of the \(L\)-block of \(k\) is
  a position (attained by the lift of a transposition).
- `mem_chainPrefix_of_two_rows`, `exists_kpLevi_adjacentOrbit`: for consecutive
  positions \(p,p+1\le k\) in the block, every ordered cover of
  \(\widetilde B_L\backslash\widetilde M_L\) by \((\widetilde P_{\{t_0\}}\cap\widetilde M_L)\)-orbits
  has an orbit contained in `chainPrefix (p+2)` and disjoint from `chainPrefix p`: the
  orbit of a lift of \((\mathrm{perm}\,v)^{-1}\) with \(v^{-1}(k)=p\),
  \(v^{-1}(k-1)=p+1\).

## Provenance

The chain of Schubert cells of a projective space and its description by the first
nonzero entry of a row are classical. The module derives them for covered Levis from
the Library's ordered double coset covers (`KPLeviDoubleCosets`) and the description of
standard parabolics and Levis by blocks (`KPLeviWeylIntersections`).
