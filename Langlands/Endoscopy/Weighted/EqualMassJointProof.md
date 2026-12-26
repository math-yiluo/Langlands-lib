# Joint measures for equal total masses

This module proves `EqualMassJointStatement` from
`Langlands.Endoscopy.Weighted.DensityCoupling`. The theorem is
`Langlands.Endoscopy.Weighted.Unramified.equalMassJoint`, stated
for arbitrary universe levels `u` and `v`.

## The general lemma

`exists_joint_of_measure_univ_eq` proves a slightly stronger claim.
Let $\mu$ on $X$ and $\nu$ on $Y$ be s-finite measures with
$\mu(X)=\nu(Y)$, where the common value may be $\infty$. Then there
is a measure $\pi$ on $X\times Y$ with $\mathrm{fst}_*\pi=\mu$ and
$\mathrm{snd}_*\pi=\nu$, i.e. `Joint μ ν π`. Sigma-finite measures are
s-finite, so `equalMassJoint` applies the lemma directly.

## Construction

1. Write $\mu=\sum_i\mu_i$ and $\nu=\sum_j\nu_j$ with finite measures,
   using Mathlib's `sfiniteSeq` and `sum_sfiniteSeq`. Set
   $a_i=\mu_i(X)$ and $b_j=\nu_j(Y)$, all finite. Then
   $\sum_i a_i=\mu(X)=\nu(Y)=\sum_j b_j$.
2. For a sequence $a$ with partial sums $s_n=a_0+\dots+a_{n-1}$, the
   private set `cut a i` is the half-open interval $[s_i,s_{i+1})$ in
   $[0,\infty)$. It is written as
   $\{t\ge0 : s_i\le \mathrm{ofReal}(t) < s_{i+1}\}$, so that it is
   defined in $\mathbb{R}$ for every $i$. These intervals are pairwise
   disjoint (`pairwise_disjoint_cut`). Lebesgue measure gives
   `cut a i` length $a_i$ (`volume_cut`). Their union is
   $\{t\ge0 : \mathrm{ofReal}(t)<\sum_k a_k\}$ (`iUnion_cut`), which
   depends only on the total sum.
3. Put $c_{ij}=\lambda(\mathrm{cut}\,a\,i\cap\mathrm{cut}\,b\,j)$. The
   two sequences have the same total, so both families of intervals
   cover the same set. Countable additivity then gives the row sums
   $\sum_j c_{ij}=a_i$ (`tsum_volume_inter`) and, by symmetry, the
   column sums $\sum_i c_{ij}=b_j$. If $a_i=0$ or $b_j=0$ then
   $c_{ij}=0$.
4. Define
   $$\pi=\sum_i\sum_j c_{ij}\,a_i^{-1}\,b_j^{-1}\;\mu_i\otimes\nu_j .$$
   On a rectangle $s\times t$ this gives
   $\sum_i\sum_j c_{ij}a_i^{-1}b_j^{-1}\mu_i(s)\nu_j(t)$.
5. For the first marginal take $t=Y$. A term with $b_j=0$ vanishes
   because $c_{ij}=0$. Otherwise $b_j^{-1}b_j=1$, and the row sum
   leaves $a_i^{-1}a_i\mu_i(s)$. If $a_i=0$ this is $0=\mu_i(s)$,
   and otherwise it is $\mu_i(s)$. Summing over $i$ gives $\mu(s)$.
   The private lemma `tsum_weights` does this computation. The second
   marginal is the same computation after exchanging the order of
   summation (`ENNReal.tsum_comm`), using the column sums.

All quantities lie in `ℝ≥0∞`, so no summability side conditions arise.
The construction is the one sketched in the Markdown page of
`Langlands.Endoscopy.Weighted.DensityCoupling`. There it is phrased with
normalized pieces; here the normalization is the factor
$a_i^{-1}b_j^{-1}$, and pieces of mass zero get coefficient zero.
