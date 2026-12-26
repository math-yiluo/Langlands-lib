# Proof of realization of a good tempered multiset

The theorem `starCatalogKey` proves `StarCatalogKeyStatement` from the
module `Langlands.Endoscopy.CoTempered.StarCatalogKey`: a multiset $s$ of
blocks of Arthur dimension one, each of good type for the group of a
reference key $x$, with total dimension $d$ of the parity of the degree of
$x$ and, in the ordinary case, with the catalog determinant of the blocks
of $x$, is the full block multiset of a tempered key in the family of $x$
with empty bad part. This is the construction used after changing a Jordan
family in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.3–7.5.

## Both directions of degree change

The new index is computed from $d$ alone, and no step compares $d$ with the
degree of $x$, so the same argument applies when the degree goes down and
when it goes up. Only the degree-zero endpoints need separate arguments.
Lowering an even orthogonal degree to zero is the case where the
discriminant must be shown trivial. In the unitary family both degree zero
as the target and degree zero as the starting point are covered, because
the fitting test at the new index is checked directly.

## The new index (private lemma `target`)

Let $\sigma$ be a fitting representative of the parameter of $x$. In the
ordinary case $K = \mathrm{none}$, `OrdinaryDeterminants` gives a map $q$
from the base Weil group to the determinant group of the catalog. Under
$q$ the catalog determinant of a multiset becomes `PacketTable.blockDet`,
the product of the determinants of its actual blocks, at every index of the
tower. The determinant hypothesis replaces $s$ by the blocks of $x$.
`PacketTable.Presents.blockDet_eq` from `JacquetDeterminant` identifies the
block determinant of $x$ with $\det\sigma$. So for every index $H$ of the
tower and points over a common base point $w$,
$$\mathrm{blockDet}_H(s)((v,\delta),\delta) = \det \sigma((w,\delta),\delta).$$
The lemma then splits on the family of $x$. Write $n = \lfloor d/2\rfloor$:

- `oddSO m` becomes `oddSO n` and `sp m` becomes `sp n`. Degree parity
  gives $2n = d$ and $2n+1 = d$ respectively. A representative of the new
  degree with the right parity, whose determinant is the block determinant
  of $s$, has trivial determinant because $\sigma$ does. This is the test in
  `ForOddSO` and `ForSp`.
- `evenO m η` becomes `evenO n η`, keeping the discriminant, so the family
  is unchanged. The index at degree zero needs $\eta$ trivial. If $n = 0$
  then $d = 0$. Every block has positive dimension (`lPos`, `arthurPos`),
  so $s$ is empty (`blocks_eq_zero_of_dimension_eq_zero` in [GoodPartKeysProof](GoodPartKeysProof.md)). At a point $w$ where a
  nontrivial $\eta$ is not $1$, the identity above reads
  $\eta(w) = \det\sigma = \mathrm{blockDet}(0) = 1$, a contradiction. For
  positive $n$ the same identity gives the determinant test of `ForEvenO`.
- `unitary E m` becomes `unitary E d`, with the same quadratic extension.
  For $d \ne 0$ the block sign $(-1)^{d+1}$ equals the sign $(-1)^{d-1}$ in
  `ForUnitary` (`Index.unitary_blockSign`), so parity with the block sign is
  the fitting test. For $d = 0$, `ParityMatrixStatement` turns the test into
  Gram matrix equations, which hold for the empty matrix (private lemma
  `unitary`). No determinant hypothesis is used in this family.

In every case $H$ is in the family of $x$ and its degree is $d$. Any
representative at $H$ with parity for the block sign of $H$ and determinant
$\mathrm{blockDet}_H(s)$ fits $H$.

## Construction of the representation

`IndexParameterStatement` gives some parameter at $H$, and hence a key
$y_0$ at $H$. It is used only to read the good type at $H$. Enumerate $s$
as $b_1,\dots,b_m$. For each $j$ take `diagonalD` of the block
`B.block H f b_j`: the diagonal action on the Deligne factor, with trivial
Arthur action. It is tempered (`diagonalD_tempered`). The block $b_j$ has
good type for the group of $x$. `CatalogConditions.good` transfers this to
the group of $y_0$, since both have the same family and degree parity.
`TensorCatalog.good` turns it into parity of `B.block H f b_j` for the block
sign of $H$. The same bilinear form serves the diagonal restriction
(private lemma `diagonal_parity`).

`StarBlockAssemblyStatement`, applied with `DirectSumLStatement` and
`ParityMatrixStatement` and the sign $\pm 1$ of private lemma `sign`,
assembles these blocks into a tempered $\Phi$ of degree
$\sum_j \dim b_j = d$. It has the same parity, its trace is the sum of the
block traces and its determinant is their product. The determinant of a
diagonal restriction at $((w,\delta),a)$ is the determinant of the block at
$((w,\delta),\delta)$, so $\det\Phi$ is $\mathrm{blockDet}_H(s)$ and $\Phi$
fits $H$. The key $y$ is $H$ with the class of $\Phi$, and it is tempered.

## The blocks of the new key

`Presents y` gives a representative $\tau$ of the class of $\Phi$. Its
trace is the sum of the block traces over the blocks of $y$. The two
representatives are conjugate, so their traces agree (private lemma
`trace_eq`). For a block of Arthur dimension one, the diagonal restriction
has the trace of the block (private lemma `block_trace`).
`TensorCatalog.tensor_trace` factors the block trace through `slTrace` of
the Arthur factor, and the Arthur factor of length one has constant trace
$1$ (private lemma `lengthOne`). So the sums of block characters over the
blocks of $y$ and over $s$ agree at every point. The block characters at $H$
are linearly independent (`CatalogConditions.independent`), so the two
multisets are equal (private lemma `blocks_eq`, which compares the
finitely supported multiplicity functions of the multisets).

## Empty bad part

A block in the bad part of $y$ lies in the blocks of $y$, which form $s$,
so it has good type for the group of $x$. By `CatalogConditions.good` it
also has good type for the group of $y$. The field `other` of the parameter
rules this out for bad blocks, so the bad part of $y$ is empty.

The main theorem runs under `maxHeartbeats 2400000`.
