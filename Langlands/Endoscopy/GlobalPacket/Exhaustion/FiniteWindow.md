# Detecting vectors in a bounded spectral interval

The character projections of Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §2.5, pp. 34–35, Theorem 2.5.2, lead to comparisons
on a selected discrete subspace. The following Hilbert space argument
supports uniform rank estimates there. It is derived from the counting
condition in `FixedSpectrum` and the closed isotypic sum `SelectedTrace.space`.

For $L\ge 1$, `Selected.window` is the algebraic sum of the nonzero blocks
whose eigenvalue has norm at most $L$. For any finite set of such blocks,
their number is at most the sum of their dimensions. The spectral count
bounds the sum by $C(1+L)^b$. Thus there are only finitely many such blocks,
and `finite_window` follows from finite dimension of each block.

Let $P$ be a subspace of profile vectors, stable under projection onto each
irreducible subrepresentation. Let $U$ be a finite-dimensional subspace.
`Detects` requires that for each irreducible copy $V$ of a selected class,
every nonzero vector of $V\cap P$ pairs nontrivially with some vector of
$V\cap U$. This allows a common spectral window to be used for $U$.

`Detects.finite` proves finite dimension of the intersection of $P$ with the
closed sum of all selected isotypic parts. Indeed, suppose a vector in the
intersection projects to zero on $U$. Its projection onto each such $V$
lies in $P$ and is orthogonal to $V\cap U$, so it vanishes. The vector is
therefore orthogonal to the closed sum of all copies in each class and hence
to the whole selected space. This proves injectivity of projection onto $U$
on the intersection. No closedness hypothesis on $P$ is needed.
