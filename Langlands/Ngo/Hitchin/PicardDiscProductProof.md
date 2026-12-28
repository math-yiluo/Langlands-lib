# Proof that the stack kernel is the product of the local kernels

`Langlands.Ngo.Hitchin.picardDiscProduct` proves
`Langlands.Ngo.Hitchin.PicardDiscProductStatement` (module
`Langlands.Ngo.Hitchin.PicardDiscProduct`). The conclusion is the product
description of the kernel of $\mathrm{Bun}_J\to\mathrm{Bun}_H$ in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
§4.9.1 (pp. 68–70). The stack kernel is represented by a group scheme isomorphic to
the product $\prod_{x\in S}Q_x$ of the local kernels.

## The reduction

`picardDiscProduct_of` derives the statement from
`PicardDiscReductionOfFiniteTypeStatement` (module
`Langlands.Ngo.Hitchin.PicardDiscReductionOfFiniteType`), which gives the same
representation together with the identification of each factor with a local
reduction.

Fix the data of `HasPicardDiscProduct`. For each $x\in S$ the hypothesis gives a
formal disc $d_x$ centred at $x$ with `IsPicardDiscKernel` for the map induced by
$j$ on $d_x$ and $Q_x$. The tactic `choose` selects these discs. We use three
consequences of `IsPicardDiscKernel`.

- The base changes of $J$ and $H$ to $d_x$ are affine and smooth.
- $Q_x$ is affine and smooth over $\Omega$. Smoothness implies that $Q_x$ is
  locally of finite type by instance search.
- The type of `KernelPresentation`s of the local kernel by $Q_x$ is nonempty,
  so we can choose a presentation $P_x$.

These are exactly the hypotheses of `PicardDiscReductionOfFiniteTypeStatement`
for the discs $d_x$ and the presentations $P_x$. Its conclusion gives a
`PicardKernelRepresentation` $R$ and an isomorphism $R.\mathrm{group}\cong\prod_x Q_x$,
and the identification with the local reductions is forgotten.

## The theorem

`picardDiscProduct` applies `picardDiscProduct_of` to
`picardDiscReductionOfFiniteType` (module
`Langlands.Ngo.Hitchin.PicardDiscReductionOfFiniteTypeProof`).
