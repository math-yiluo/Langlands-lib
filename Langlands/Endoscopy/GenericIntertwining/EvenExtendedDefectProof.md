# Last-axis symmetry of the even orthogonal correction

`evenExtendedDefect` proves `EvenExtendedDefectStatement` from
`Langlands.Endoscopy.GenericIntertwining.EvenExtendedDefect`. The statement is the
type D symmetry used in the p-adic application of AGIKMS v3, §1.7 and Appendix A.6,
Lemma A.6.1, to the full even orthogonal group; the archimedean case is treated
separately.

## Setting

Let `L M N : Levi .even n` with `L.FullRelative M a`, `M.FullRelative N b` and
`L.extended = true`. Write $s$ for `swapLast n`, the signed permutation that
changes the sign of the last coordinate and fixes the others. The returning set
`returning .even a b` consists of the positive type D coroots $r$ with $-a r$ and
$b(a r)$ positive, and `defect .even a b` is the sum of its elements.

## Proof

1. **Both permutations fix the last index.** The third clause of
   `Levi.FullRelative` gives `a.perm i = i` for the last index from
   `L.extended = true`. Its second clause gives `L.extended = M.extended`, so
   `M.extended = true` and the third clause of `M.FullRelative N b` gives the same
   for `b.perm`.

2. **The actions commute with $s$.** `Even.Chart.act_swapLast` (in
   `Langlands.Endoscopy.Classical.TitsEvenActionRelative`) turns the previous step
   into $a(s x) = s(a x)$ and $b(s x) = s(b x)$ for every lattice vector $x$.

3. **$s$ maps the returning set into itself.** Let $r$ be returning.
   `Even.Chart.swapLast_mem_positive` says that $s$ preserves the positive type D
   coroots, so $s r$ is positive. By step 2 and linearity, $-a(s r) = s(-a r)$
   and $b(a(s r)) = s(b(a r))$, and both are positive by the same lemma. Hence
   $s r$ is returning.

4. **Equality of finite sets.** The image of the returning set under $s$ is
   contained in it and, since `Coroot.act_injective` makes the action of $s$
   injective, has the same cardinality. `Finset.eq_of_subset_of_card_le` gives
   the first conclusion.

5. **The last coordinate vanishes.** `Coroot.fixed_sum` (in
   `Langlands.Endoscopy.Classical.TitsCentralLatticeProof`) turns step 4 into
   $s(D) = D$ for $D$ = `defect .even a b`. Evaluating at the last index $i$ with
   `Even.Chart.swapLast_act` gives $-D_i = D_i$ in $\mathbb Z$, so $D_i = 0$ by
   `omega`.
