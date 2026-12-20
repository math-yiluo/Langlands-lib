# Proof of the Jacquet slice comparison for adjacent GL blocks

`jacquetSliceStatement` proves `JacquetSliceStatement` (module
`Langlands.Endoscopy.GenericIntertwining.BlockJacquetSliceStatement`): for
a block shape $B$ of $\mathrm{GL}_N$ over a $p$-adic field, irreducible
tempered blocks $\pi$ and consecutive labels $i,j$, the property
`HasJacquetSlices ν π hij` holds. This is the reduction of the Jacquet
comparison to a merged pair of adjacent blocks in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §§2.1–2.3 (Lemma 2.2.1). The
Lean proof assembles results of the Library as follows.

Fix a nonzero Levi Whittaker form $\omega$ on the tensor product of the
blocks and full Jacquet families $\Omega$ and $\Omega'$ for $\omega$ and
for its reindexing `permutedDual π (Equiv.swap i j) ω` in the exchanged
order.

1. **The pair form.** By `productWhittakerForm_of_tempered`, $\omega$ is,
   on pure tensors, a scalar times a product of Whittaker functionals on
   the blocks (`ProductWhittakerForm`), because each block is irreducible
   and tempered. `ProductWhittakerForm.pair` then gives a nonzero Levi
   Whittaker form $\eta$ on the pair $(B_i,B_j)$ such that, at every
   parameter $s$, some outside functional $\alpha$ satisfies
   $\omega(x)=\eta(\text{adjacentPairSliceValue}(\alpha,x))$ for all $x$.
   This $\eta$ is the form whose existence `HasJacquetSlices` asserts.
2. **Detection on the cells.** `testsOnCell_of_tempered` gives
   `TestsOnCell` at every parameter for $\omega$, and, applied to the
   exchanged blocks `permutedBlocks (Equiv.swap i j) π` (again irreducible
   and tempered, being the same blocks in another order), for the
   reindexed form; `permutedDual_ne_zero` and `permutedDual_mem` show that
   the reindexed form is nonzero and a Levi Whittaker form.
3. **The charts.** `pairJacquetChart` and `pairJacquetChart_swap`
   (module `Langlands.Endoscopy.GenericIntertwining.BlockSliceCharts`)
   give Jacquet charts for both orders of the pair with the common outer
   cell of the shape $D$ obtained by merging the pair. Its cell measure is
   s-finite by `sFinite_jacquetCell`.
4. **Descent.** For arbitrary pair Jacquet families $\Gamma$ and
   $\Gamma'$ for $\eta$ and its reindexing,
   `sliceDescent_of_charts` combines the two charts, the four Jacquet
   families, the two detection statements and the factorization of
   step 1 into `SliceDescent hij Ω Ω' Γ Γ'`.

## Measure and representative normalizations

- **Measures.** The additive Haar measure $\mu$ on $F$ is the self-dual
  measure `ν.val.measure` of the statement, for both full and both pair
  Jacquet families. For a block shape $C$ the Jacquet cell
  `jacquetCell F C μ` is integrated against the measure that
  `jacquetCell_measure_eq` identifies with the product
  $\mu^{\otimes}$ over the inversion roots of the long permutation
  $p_C$ of $C$. The charts carry the product of the cell measures of the
  pair shape $Q=(B_i,B_j)$ (or $Q'=(B_j,B_i)$) and of the merged shape
  $D$ to the cell measure of $B$ (or $B'$); this is the Fubini step in
  computing the full Jacquet integral in stages, and no constant appears
  because all measures are products of the same $\mu$.
- **Representatives.** Each cell is based at the Tits lift $L_C$ of
  $p_C$ (`long F C`). The pair embedding $I_2$ satisfies
  $L_B=L_D\,I_2(L_Q)$ and $L_{B'}=L_D\,I_2(L_{Q'})$ with the same $D$, so
  a point of the full cell is written as
  $L_B^{-1}e(x,y)=I_2(L_Q^{-1}x)\,L_D^{-1}y$, with outer representative
  $g(y)=L_D^{-1}y$ common to both orders.
- **Characters and modulus.** Conjugation by $L_D$ carries the
  pair Whittaker character to the restriction of the full one, so the
  inverse full character of $e(x,y)$ is the inverse pair character of
  $x$ times the weight $\chi(y)=\psi_N(y)^{-1}$, again common to both
  orders. The outer half modulus $\delta_2$ is trivial on
  $L_Q^{-1}x$, since this matrix has determinant of norm one; hence no
  modulus factor enters the comparison of the inner integrals.
