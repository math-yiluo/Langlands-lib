# Proof of the dimension of the stack kernel

`Langlands.Ngo.Hitchin.picardDiscDefect` proves
`Langlands.Ngo.Hitchin.PicardDiscDefectStatement` (module
`Langlands.Ngo.Hitchin.PicardDiscProduct`).
The conclusion is the dimension count of
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.9.1 (pp. 68–70). When the local kernels $Q_x$ at the points $x\in S$
have dimensions $n_x$, the stack kernel is represented by a smooth group scheme
isomorphic to $\prod_x Q_x$, and the global defect is $\sum_x n_x$.

## The reduction

`picardDiscDefect_of` derives the statement from `PicardDiscProductStatement`.

Fix the data of the statement. For each $x\in S$, `IsPicardDiscKernel` (from the
hypothesis at $x$) gives that $Q_x$ is affine and smooth over $\Omega$. The product
statement gives a `PicardKernelRepresentation` $R$ and an isomorphism
$e:R.\mathrm{group}\cong\prod_x Q_x$ of group schemes over $\Omega$. Let $e'$ be the
underlying isomorphism of schemes over $\Omega$.

- Dimension. The underlying schemes of $R.\mathrm{group}$ and $\prod_x Q_x$ are
  homeomorphic through $e'$, so they have the same topological Krull dimension
  (`IsHomeomorph.topologicalKrullDim_eq`). `PicardDisc.product_dimension` (module
  `Langlands.Ngo.Hitchin.CameralPicardDefectProof`) computes the dimension of a
  finite product of smooth affine group schemes over an algebraically closed field
  as the sum $\sum_x n_x$ of the dimensions of the factors. Hence $R$
  witnesses `HasGlobalDefect (geometricCurve X t) j (∑ x, n x)`.
- Smoothness. $\prod_x Q_x$ is smooth over $\Omega$ by `prop_pi_hom`
  (`Langlands.GroupScheme.ProductProperties`), smooth morphisms being stable under
  composition and base change and containing the identities (a local instance of
  `MorphismProperty.ContainsIdentities`). Smoothness transfers along $e'^{-1}$ by
  `ObjectProperty.prop_of_iso` applied to `MorphismProperty.overObj Smooth`,
  the property of being smooth over $\Omega$.
- The isomorphism $e$ itself gives the last clause.

## The theorem

`picardDiscDefect` applies `picardDiscDefect_of` to
`picardDiscProduct` (module `Langlands.Ngo.Hitchin.PicardDiscProductProof`).
