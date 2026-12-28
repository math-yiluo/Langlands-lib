# Proof of the product description with local reductions

`Langlands.Ngo.Hitchin.picardDiscReductionOfFiniteType` proves
`Langlands.Ngo.Hitchin.PicardDiscReductionOfFiniteTypeStatement`
(module `Langlands.Ngo.Hitchin.PicardDiscReductionOfFiniteType`). The conclusion is the
product description of the kernel of $\mathrm{Bun}_J\to\mathrm{Bun}_H$ in Ngô Bảo
Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
§4.9.1 (pp. 68–70), refined by the identification of each factor with the local
reduction at a chosen disc.

## The reduction

`picardDiscReductionOfFiniteType_of` derives the statement from
`PicardDiscAffineReductionStatement` (the description on affine tests,
`Langlands.Ngo.Hitchin.PicardDiscAffine`), `PicardKernelThinStatement` (thinness
of the stack kernel, `Langlands.Ngo.Hitchin.PicardKernelThin`) and
`PicardKernelAffineExtensionStatement` (extension of a representation from affine
tests, `Langlands.Ngo.Hitchin.PicardKernelAffineExtension`).

Fix the curve $X$ over $k$, the geometric point
$t:\operatorname{Spec}\Omega\to\operatorname{Spec}k$, the map $j:J\to H$ of smooth
affine commutative group schemes over $X_\Omega$, the open $V$ over which $j$ is an
isomorphism, the finite set $S$ of points with marks outside $V$, the affine group
schemes $Q_x$ locally of finite type over $\Omega$, the discs $d_x$ centred at $x$,
and the kernel presentations $P_x$.

1. The affine statement, applied to the same data, gives bijections $\beta_A$ from
   the classes of the stack kernel over $\operatorname{Spec}A$ to the
   $A$-points of $\prod_x Q_x$, natural in the $\Omega$-algebra $A$, multiplicative on
   kernel products (`IsKernelProduct`), and such that the $x$-component of
   $\beta_A[F]$ is the class of the local reduction of $F$ at $d_x$ under $P_x$
   (`IsDiscReduction`).
2. The thinness statement, applied to $j$, $V$ and $S$, says that every fibre
   `picardKernelFiber` over a scheme over $\Omega$ has at most one arrow between
   two objects.
3. The product `GroupScheme.pi Q` is affine and locally of finite type over
   $\Omega$ by `prop_pi_hom` (`Langlands.GroupScheme.ProductProperties`), since
   every factor is.
4. The extension statement, applied to $Y=X_\Omega$ over $\operatorname{Spec}\Omega$,
   to $G=\prod_x Q_x$ and to $\beta$, gives a `PicardKernelRepresentation` $E$ with
   an isomorphism $e:E.\mathrm{group}\cong\prod_x Q_x$ such that, on every affine
   test, the point of $F$ composed with $e$ is $\beta_A[F]$.

$E$ and $e$ are the representation and isomorphism required. For the last clause,
reassociate the composite of the point of $F$ with $e$ and the projection to $Q_x$,
rewrite with the identity of step 4, and apply the reduction clause of step 1.

In Lean, the group $G$ is left for unification and read off the type of $\beta$.
The multiplicativity hypothesis and the final reduction clause are passed with
`backward.isDefEq.respectTransparency` (and its `.types` variant) enabled and
`with_reducible exact`. The two sides differ only in auxiliary proof constants
inside the setoid of `Quotient.mk`, which the default unification does not
identify within the heartbeat limit.

## The theorem

`picardDiscReductionOfFiniteType` applies `picardDiscReductionOfFiniteType_of`
to `picardDiscAffineReductionStatement` (module `Langlands.Ngo.Hitchin.PicardDiscAffineProof`),
`picardKernelThin` (module `Langlands.Ngo.Hitchin.PicardKernelThinProof`) and
`picardKernelAffineExtension` (module
`Langlands.Ngo.Hitchin.PicardKernelAffineExtensionProof`).
