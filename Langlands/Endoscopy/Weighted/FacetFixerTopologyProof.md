# Openness and compactness of full facet fixers

The module `Langlands.Endoscopy.Weighted.FacetFixerTopologyProof` studies the
full fixer `Chart.fixer C v` of `FacetModelPieces`. This is the subgroup of
rational points $g$ of the chart group with valuation height zero whose
geometric adjoint action preserves every split bound `C.splitBound v d`
(in both directions). The topology on rational points is
`rationalPointTopology`. The module proves:

- `FixerTopology.isOpen_fixer`: every full fixer is open, for every chart and
  every rational position;
- `FixerTopology.isCompact_fixer`: every full fixer is compact, assuming
  `BruhatTits.RationalPoints.AdjointEntryBoundednessStatement`;
- `fixerTopology_of_adjointEntryBoundedness`:
  `AdjointEntryBoundednessStatement` implies `FixerTopologyStatement`.

The hypotheses of `FixerTopologyStatement` on Waldspurger goodness, the rank,
normalization, realization and position are not used. Openness holds for
every chart. Compactness uses only that the chart group is connected
reductive (the field `redG` of the chart). The module does not prove
`AdjointEntryBoundednessStatement`.

## Norms and weighted coordinates

Let $K=F^{\mathrm{sep}}$. Give $F$ the norm `LocalGalois.localNormedField`
and $K$ the spectral norm, which is nonarchimedean
(`isNonarchimedean_spectralNorm`). Let $s=$ `LocalField.localLogScale F` $>0$
and let $\operatorname{ord}$ be `LocalField.algebraicExtensionAddValuation F K`.

- `le_ord_iff`: $c\le\operatorname{ord}(z)\iff\|z\|\le e^{-cs}$. Both sides
  hold at $z=0$; otherwise $\operatorname{ord}(z)=-\log\|z\|/s$.
- `coords C`: the $K$-linear map from the geometric Lie algebra to
  $K^{J}$, $J=\mathrm{Fin}(\operatorname{rk}X)\sqcup R$. It applies
  `C.expand.symm`, then records the toral part on the integral basis
  `Module.finBasis ℤ D.X` of the character lattice and all root entries
  (`readBasis`). It is injective (`coords_injective`), because an integral
  linear map is determined by its values on a basis.
- `weight F v`: weight $1$ on toral coordinates and $e^{v(\alpha_a)s}$ on
  the root $a$. `scale F d` $=e^{-ds}$, with `scale_add`, `scale_pos`,
  `scale_nonneg` and `scale_unbounded` (every real is below some
  `scale F d`).
- `le_ord_of_basis`: a lower bound for $\operatorname{ord}$ on the toral
  values at the basis characters holds at every character. The characters
  satisfying it form a subgroup, by the ultrametric inequality.
- `splitBound_iff`: `C.splitBound v d Y` holds iff
  $\|\texttt{coords}\ C\ Y\ j\|\le e^{-ds}\,\texttt{weight}_j$ for all $j$.
  Indeed `rootDepth v d a` $=d-v(\alpha_a)$, and
  $e^{-(d-v(\alpha_a))s}=e^{-ds}e^{v(\alpha_a)s}$.

Thus split bounds of depth $d$ are weighted bounds of radius `scale F d`, in
the sense of `FixerNormBounds`.

## The adjoint action in coordinates

- `valuationHeight_eq_zero_iff`: valuation height zero is membership in
  `Plancherel.rationalCommonNormKernel`
  (`Plancherel.mem_rationalCommonNormKernel_iff_valuation`).
- `geometricAdjoint_eq`: the geometric adjoint action of $g$ is the scalar
  extension of the rational adjoint action, transported by
  `Lie.kernelScalarExtension C.G K`
  ($\kappa:K\otimes_F\mathfrak g(F)\cong\mathfrak g(K)$;
  `Lie.kernelScalarExtension_adjoint`).
- `adjoint_matrix_apply`: for finite Lie coordinates `c`, the $(i,j)$ entry
  of `(Lie.adjointRepresentation c).rationalMatrix g` is coordinate $i$ of
  $g\cdot e_j$. Here $e_j$ is the vector with coordinates the $j$-th unit
  vector, and the proof uses `MatrixRepresentation.rationalMatrix_eq_affineMatrix`,
  `Lie.adjointRepresentation_affineAction` and `Matrix.mulVec_single_one`.
  `coordBasis c` is the basis $(e_j)$ (`Module.Basis.ofEquivFun`).
- `fixer_preserves`: an element of the full fixer preserves the weighted
  bounds of every radius `scale F d`, in the form required by
  `FixerNormBounds.exists_bound`.

## Openness

`exists_nhds_diff`: for every $q>0$ there is an open neighbourhood $U$ of
$1$ such that, for $g\in U$, $t\ge0$ and $Y$ with weighted bound of radius
$t$,
$$
\|\texttt{coords}\ C\ (\mathrm{Ad}(g)Y)_j-\texttt{coords}\ C\ Y_j\|\le q\,t\,
\texttt{weight}_j .
$$
Apply `FixerNormBounds.exists_diff` to the basis `coordBasis` of
`Lie.finiteCoordinates C.G`, to $\kappa$, `coords C` and `weight F v`. This
gives $\varepsilon$. Let $U$ be the set of $g$ with
$\|L_j(g\cdot e_k)-L_j(e_k)\|<\varepsilon$ for all $k,j$, where
$L_j(x)=\texttt{coords}\ C\ (\kappa(1\otimes x))_j$. Each $L_j$ is
$F$-linear on the finite-dimensional rational Lie algebra with its module
topology, hence continuous (`IsModuleTopology.continuous_of_linearMap`).
The action is continuous by `RationalLie.adjoint_continuous`, so $U$ is
open, and it contains $1$.

`isOpen_fixer`: take $q=1$. By the ultrametric inequality in $K$, each
$g\in U$ preserves every split bound in the forward direction. Let $N$ be the
intersection of `Plancherel.rationalCommonNormKernel`, $U$ and $U^{-1}$. It
is open, by `Plancherel.isOpen_rationalCommonNormKernel` and the continuity
of inversion in the topological group of rational points
(`rationalPoint_isTopologicalGroup`). For $g\in N$ both $g$ and $g^{-1}$
preserve every split bound, so the preservation is an equivalence, and $g$
has valuation height zero. Hence $N\subseteq$ `C.fixer v`, the fixer is a
neighbourhood of $1$, and a subgroup that is a neighbourhood of $1$ is open
(`Subgroup.isOpen_of_mem_nhds`).

## Compactness

`hasBoundedRationalEntries_fixer`: the adjoint matrices
`(Lie.adjointRepresentation (Lie.finiteCoordinates C.G)).rationalMatrix g`
of the elements of the fixer have bounded entries
(`MatrixRepresentation.HasBoundedRationalEntries`).
`FixerNormBounds.exists_bound`, with radii `scale F d` and the bounds from
`fixer_preserves`, gives one real $R$ that bounds the norms of all entries,
by `adjoint_matrix_apply`. Choose $b\in F$ with $\|b\|>\max(R,1)$
(`NormedField.exists_lt_norm`). Then $b\ne0$, and every entry $m$ has
$\|m\|\le\|b\|$, that is $m\le_v b$
(`GaloisCohomology.Local.localNormedField_le_iff_vle`).

`isCompact_fixer`: the fixer lies in the common norm kernel and has bounded
adjoint entries, so `AdjointEntryBoundednessStatement` (applied with
`C.redG`) makes it algebraically bounded. An open subgroup is closed
(`Subgroup.isClosed_of_isOpen`). A closed algebraically bounded set of
rational points of an affine scheme of finite type over a nonarchimedean
local field is compact (`localFieldAffineBoundedCompactness_proof`; compare
Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, §2.2).
