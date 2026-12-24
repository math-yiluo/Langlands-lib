# Openness of the kernel of the reduction at the origin

The module `Langlands.Endoscopy.Weighted.FacetOriginKernelOpenProof` proves

- `Langlands.Endoscopy.Weighted.Facet.originKernelOpen :
  OriginKernelOpenStatement.{i,x,y,r,u}`,

where `OriginKernelOpenStatement` is stated in `FacetOriginReduction`. Let
$F$ be a nonarchimedean local field, $K=F^{\mathrm{sep}}$ and
$\mathcal O_K$ = `sepClosureIntegers F`. Fix a chart `C`, an integral model
`M : C.OriginModel S` at the origin (so `M.model` is an integral model of the
base change of `C.G` to $K$ over $\mathcal O_K$, and `M.special` identifies the
points of its special fibre with geometric points of the split group of `S`),
a rational position `v` and a torus point `h` with
`hle : C.fixer v ≤ M.integral h`. The statement says that the points of the
full fixer `C.fixer v` whose reduction `M.fixerReduction h hle` is trivial
form an open subset of the rational points of `C.G`, for the topology
`rationalPointTopology F C.G.X`. The hypothesis `C.Shift v h` of the
statement is not used.

## The argument

Write $\operatorname{conj}(g)$ for `Chart.OriginModel.conjugate (C.point h) g`,
the section of the base change obtained from the rational point $g$ by
passing to $K$-points and conjugating by the torus point `C.point h`. Choose
a finite set $T$ generating the coordinate ring of `M.model` as an
$\mathcal O_K$-algebra (the model is of finite type). For a coordinate $a$
put $c_a(g)$ = `M.model.coordinateAlgHom (conj g) a` $\in K$, and let

$$U=\{g : \|c_a(g)-c_a(1)\|<1 \text{ for all } a\in T\},$$

with the spectral norm on $K$. Then:

1. $U$ is open, since each $c_a$ is continuous.
2. If $g\in U$ lies in the full fixer, then by `hle` the section
   $\operatorname{conj}(g)$ is the generic point of an integral section $s$.
   The integral coordinates of $s$ and of $1$ on $T$ differ by integers of
   spectral norm less than one, hence by elements of the maximal ideal of
   $\mathcal O_K$. Since $T$ generates, $s$ and $1$ have the same reduction
   modulo the maximal ideal, so $s$ lies in the first congruence kernel, which
   is the kernel of the reduction of `M.model`. Hence
   `M.fixerReduction h hle g = M.special (M.model.reduction s) = 1`.
3. So $U\cap$ `C.fixer v` lies in the kernel. The full fixer is open
   (`FixerTopology.isOpen_fixer`), so $U\cap$ `C.fixer v` is an open
   neighbourhood of $1$. A subgroup of a topological group that is a
   neighbourhood of $1$ is open (`Subgroup.isOpen_of_mem_nhds`); the rational
   points form a topological group by `rationalPoint_isTopologicalGroup`.

## Topologies and continuity

The field $F$ carries the norm `LocalGalois.localNormedField F` and $K$ the
spectral norm (`spectralNorm.nontriviallyNormedField`), as local instances.

- `originKernelGeometricTopology` (local instance): the evaluation topology
  `GroupScheme.affinePointsTopologicalSpace` on `GeometricLie.Points K G`,
  with the spectral-norm topology on $K$;
  `originKernelGeometricTopologicalGroup` (local instance): for an affine
  group scheme these points form a topological group
  (`GroupScheme.affinePointsIsTopologicalGroup`).
- `continuous_sectionsCoeffEquiv`: for a topological commutative ring $R$
  and an affine group scheme over $R$, `AffineWeil.sectionsCoeffEquiv R G` is
  continuous from `rationalPointTopology` to the evaluation topology. It has
  the same underlying morphisms as the homeomorphism
  `rationalPointsAffineHomeomorph G`.
- `continuous_geometricPoint`: `geometricPoint G`, which passes from rational
  points to points with coefficients in $K$, is continuous. It is
  `continuous_sectionsCoeffEquiv` followed by
  `GroupScheme.continuous_affinePointMap` for the algebra map $F\to K$, which is
  continuous (`continuous_algebraMap`).
- `continuous_sectionsEquiv`: `sectionsEquiv G`, which reads points with
  coefficients in $K$ as sections of the base change, is continuous into
  `rationalPointTopology K`. It agrees with the composite of the homeomorphism
  `affinePointsRingPointHomeomorph`, the homeomorphism
  `ringPointBaseChangeEquiv F K K G.X` (`isHomeomorph_ringPointBaseChangeEquiv`)
  and the inverse of `rationalPointHomeomorph K`. The two maps are compared on
  underlying morphisms into the fibre product: both components are checked
  with `pullback.hom_ext`, using `Lie.affineBaseChangeEquiv_left`,
  `ringPointBaseChangeEquiv_left_fst` and the structure morphisms.
- `continuous_conjugate`: for a chart `C` and a point $g$ of `C.G` with
  coefficients in $K$, `Chart.OriginModel.conjugate g` is continuous, as the
  composite of `continuous_geometricPoint`, multiplication by $g$ and
  $g^{-1}$ in the topological group of points over $K$, and
  `continuous_sectionsEquiv`.

## Coordinates and valuations

- `coordinateAlgHom_integralPointMap`: for an integral model `N` over a
  domain $R$ with fraction field $K'$, the model coordinate $a$ of the generic
  point of an integral section $s$ is the image in $K'$ of the integral
  coordinate `N.integralCoordinateAlgHom s a`. This follows from
  `IntegralModel.genericModelPointEquiv_integralPointMap` and
  `affineSchemePointEquiv_changeRing`.
- `ord_pos_of_norm_lt_one`: if $\|z\|<1$ in $K$ then
  $\operatorname{ord}(z)>0$, where $\operatorname{ord}$ is
  `LocalField.algebraicExtensionAddValuation F K`. For $z\ne0$ the value
  $c=-\log\|z\|/s$, with $s$ = `LocalField.localLogScale F` $>0$, is positive
  and satisfies $c\le\operatorname{ord}(z)$ by `FixerTopology.le_ord_iff`.
- `mem_maximalIdeal_of_norm_lt_one`: an integer of $K$ of spectral norm less
  than one lies in the maximal ideal of $\mathcal O_K$, by the previous item
  and `residue_eq_zero_iff_addValuation`.

## The kernel

- `fixerReduction_eq_one`: if a point $g$ of the full fixer has
  $\operatorname{conj}(g)$ equal to the generic point of an integral section
  $s$ with trivial reduction, then `M.fixerReduction h hle g = 1`. The
  integral section attached to $g$ by `fixerReduction` is $s$, by injectivity
  of `integralPointMap`.
- `isOpen_ker_fixerReduction`: the kernel of `M.fixerReduction h hle`, mapped
  into the rational points, is open. This is the argument above: $T$ comes
  from `Algebra.FiniteType`, continuity of $c_a$ from
  `IntegralModel.continuous_coordinateAlgHom_apply_generic` and
  `continuous_conjugate`, membership in the first congruence kernel from
  `IntegralModel.reductionAt_eq_iff_of_adjoin_eq_top` with $n=1$, and
  `IntegralModel.congruenceKernelAt_one` identifies that kernel with the kernel
  of the reduction.
- `originKernelOpen`: the statement, from `isOpen_ker_fixerReduction`.
