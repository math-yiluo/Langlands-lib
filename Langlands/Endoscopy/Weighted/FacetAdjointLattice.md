# Integral adjoint position of the full fixer of a chart position

Module `Langlands.Endoscopy.Weighted.FacetAdjointLattice`.

`Langlands.GroupScheme.Dynamic.AdjointIntegralPosition K ν` (from
`Langlands.GroupScheme.Dynamic.IwasawaDeterminantSignStatement`) says that a subgroup
`K ⊆ G(F)` and a cocharacter `ν` of `G` admit one system of finite coordinates of `Lie G` in
which every adjoint matrix `Ad(k)`, `k ∈ K`, and every weight projector of `Ad ∘ ν` have entries
in `𝒪[F]`. It is the integrality hypothesis of the sign statement
`IwasawaDeterminantSignStatement` for the adjoint determinant on Iwasawa factors.

This module proves the hypothesis for the full fixer of a position `v` in the apartment of a
chart `C` and every cocharacter `ν` whose dynamic centralizer is the image of a restricted
chart. Its final result is `Facet.Inherited.adjointIntegralPosition`. For inherited data `Y`,
the integral points of the base model `Y.base.model` are in integral adjoint position with every
cocharacter whose dynamic centralizer is the image of the Levi `Y.i`.

The mathematics is the depth-zero Moy–Prasad lattice `𝔤_{x,0}` of a point `x` of the apartment
(Moy and Prasad, *Unrefined minimal K-types for p-adic groups*, Invent. Math. 116 (1994)).
The stabilizer of `x` preserves it. The lattice is the direct sum of its toral part and its
intersections with the root spaces, so it is also preserved by the weight projectors of every
cocharacter of the apartment torus. In coordinates adapted to the lattice, both kinds of
operators are integral matrices.

## Weight parts and extension of scalars (namespace `Langlands.GroupScheme.Lie.FiniteCoordinates`)

- `weightPart_lieKernelMapLinear_base c L ν n Z`: for finite coordinates `c` of `Lie G` over `F`
  and a field extension `L` of `F`, the weight part `c.weightPart L ν n` applied to the
  extension of a rational vector `Z` is the extension of `c.weightPart F ν n Z`. Both sides are
  compared in the coordinates `c.equiv` over `L`. `equiv_matrixEnd` turns the weight parts into
  matrix products, the naturality of `c` turns the coordinates of an extended vector into the
  image of the rational coordinates, and `RingHom.map_mulVec` moves `algebraMap F L` past the
  matrix product.

## Lattices and adapted coordinates (namespace `Langlands.Endoscopy.Weighted.AdjointLattice`)

- `isLattice_of_isCompact_of_isOpen L hc ho`: over a nonarchimedean local field `F`, a compact
  open `𝒪[F]`-submodule `L` of a finite-dimensional `F`-vector space with its module topology
  is a lattice (`Submodule.IsLattice F L`). The proof uses the norm `LocalGalois.localNormedField`
  of `F`.
  - Spanning: for every vector `x`, the map `a ↦ a • x` is continuous. So some `a ≠ 0` of small
    norm has `a • x ∈ L`, because `L` is a neighbourhood of `0`. Then `x = a⁻¹ • (a • x)` lies
    in the `F`-span of `L`.
  - Finite generation: the image of `L` under the coordinate isomorphism of a basis `u` is
    compact, hence bounded by some `R`. Choose `c` with `‖c‖ > R`. Each `z ∈ L` is
    `∑ (c⁻¹ zᵢ) • (c • uᵢ)` with `‖c⁻¹ zᵢ‖ ≤ 1`, so `c⁻¹ zᵢ ∈ 𝒪[F]`
    (`LocalGalois.localNormedField_le`). Hence `L` lies in the finitely generated module
    spanned by the `c • uᵢ`, and `Submodule.FG.of_le` applies.
- `mem_iff_basis L b v`: for a basis `b` of a lattice `L` in `Lie G`, a vector `v` lies in `L`
  exactly when its coordinates in the extended basis `b.extendOfIsLattice F` are integral.
- `equiv_finiteCoordinatesOfBasis b x`: the rational coordinates of
  `Lie.finiteCoordinatesOfBasis G b` are the coordinates in the basis `b`.
- `exists_coordinates L`: for every lattice `L` in `Lie G` there are finite coordinates `c` of
  `Lie G` such that `x ∈ L` exactly when all coordinates `c.equiv x j` are integral. They are
  `finiteCoordinatesOfBasis` of the extension of a basis of `L`.
- `integral_of_preserves c L hc M hM`: in such coordinates, a matrix `M` that carries the
  coordinate vector of each vector of `L` to the coordinate vector of a vector of `L` has
  integral entries. Apply `M` to the coordinate vector `Pi.single j 1` of a vector of `L`.
- `adjointIntegralPosition_of_isLattice L K' ν hK hν`: if a lattice `L` in `Lie G` is preserved by
  `Ad(g)` for every `g ∈ K'` and by every weight part `c.weightPart F ν n`, in any finite
  coordinates `c`, then `Dynamic.AdjointIntegralPosition K' ν`. Take the coordinates of
  `exists_coordinates L`. The adjoint matrices are integral by `integral_of_preserves` and
  `adjointRepresentation_affineAction`. The weight projectors are integral by
  `integral_of_preserves` and `equiv_matrixEnd`, because the weight part over `F` is the matrix
  of the weight projector.

The last four results follow the proofs, for the Lie lattice of an integral model, of
`IntegralExponential.exists_coordinates` in
`Langlands.Endoscopy.Weighted.HyperspecialExponential.Coordinates` and
`CentralizerAdjointPosition.integral_of_preserves`.

## The depth-zero lattice of a chart (namespace `Langlands.Endoscopy.Weighted.Facet`)

The separable closure `K` of `F` carries the spectral norm, and `ord` is the normalized
valuation `LocalField.algebraicExtensionAddValuation F K`.

- `ord_algebraMap_nonneg a`: every `a ∈ 𝒪[F]` has `0 ≤ ord (algebraMap F K a)`. By
  `FixerTopology.le_ord_iff` this says `‖algebraMap F K a‖ ≤ 1`, and the spectral norm extends
  the norm of `F`.
- `Chart.splitBound_smul_of_nonneg hc hX`: scaling by `c ∈ K` with `0 ≤ ord c` preserves every
  split bound `C.splitBound v d`, since `ord (c * z) = ord c + ord z` in each coordinate.
- `Chart.depthZeroLattice C v` (definition): the `𝒪[F]`-submodule of `RationalLie.Space C.G`
  of the vectors `X` whose extension `GeometricLie.extend K C.G X` satisfies
  `C.splitBound v 0`. It is closed under addition and under `𝒪[F]` by `Chart.splitBound_zero`,
  `Chart.splitBound_add` and `Chart.splitBound_smul_of_nonneg`. `mem_depthZeroLattice` unfolds
  the membership.
- `Chart.coe_depthZeroLattice C f v`: for tame coordinates `f : C.Coordinates` the lattice is
  the coordinate lattice `f.lattice v 0`, by `Chart.Coordinates.splitBound_iff`.
- `Chart.isLattice_depthZeroLattice C f v`: it is a lattice. `latticeTopology` shows that
  `f.lattice v 0` is compact and open for the module topology, and
  `isLattice_of_isCompact_of_isOpen` applies.
- `Chart.adjoint_mem_depthZeroLattice C hg hX`: a rational point `g` with `C.Fixes v g`
  preserves the depth-zero lattice. The extension of `g • X` is the geometric adjoint of `g`
  applied to the extension of `X` (`Chart.extend_smul`), and `Fixes` makes the geometric adjoint
  preserve the split bounds.

## Weight parts of a restricting Levi (namespace `Facet.Chart.Restricts`)

Fix `hl : C.Restricts L h l` and a cocharacter `ν` of `C.G` with
`hL : SubgroupFunctor.range l = Dynamic.centralizer ν`. The module
`Langlands.Endoscopy.Weighted.FacetProjectionProof` proves the first four statements for the
coordinates `Lie.finiteCoordinates` and the Levi of a rational parabolic of inherited data
(`Inherited.Parabolic.splitBound_weightPart`). Here they hold for any finite coordinates `c` and
any restriction of charts, with the same proofs.

- `point_mem_centralizer hl hL s`: the chart torus points lie in the dynamic centralizer of `ν`,
  since they come from torus points of `L` (`hl.torus`).
- `expand_toral_mem_range hl H`: the toral chart vectors `C.expand (H, 0)` lie in the geometric
  Lie algebra of `L`, by `hl.expand`.
- `weightPart_of_mem_range hl hL c hX n`: on the geometric Lie algebra of `L`, the weight part
  `c.weightPart K ν n` is the identity for `n = 0` and zero otherwise. The rational Lie algebra
  of `L` is the weight-zero space of `ν` (`mem_range_of_represented_iff`, `dynamicLie`), its
  geometric Lie algebra is spanned by extensions of rational vectors
  (`Lie.range_targetMapLinear_le_span`), and on those `weightPart_lieKernelMapLinear` applies.
- `splitBound_weightPart hl hL c n hX`: every weight part preserves every split bound. It is an
  idempotent (`weightPart_mul`) that commutes with the adjoint action of the chart torus points
  (`weightPart_mul_adjoint_of_mem_centralizer`) and acts on the toral vectors as the identity or
  as zero. `Chart.splitBound_of_select` applies.
- `adjointIntegralPosition hl hL f v K' hK`: for tame coordinates `f` of `C`, every subgroup
  `K'` of rational points all of which fix `v` (`C.Fixes v g`) is in integral adjoint position
  with `ν`. Apply `adjointIntegralPosition_of_isLattice` to `C.depthZeroLattice v`. The adjoint
  condition is `adjoint_mem_depthZeroLattice`. For the weight parts,
  `weightPart_lieKernelMapLinear_base` turns the extension of `c.weightPart F ν n X` into
  `c.weightPart K ν n` applied to the extension of `X`, and `splitBound_weightPart` applies.

## Inherited data

- `Inherited.adjointIntegralPosition Y hL`: for inherited data `Y` and a cocharacter `ν` of
  `Y.C.G` with `SubgroupFunctor.range Y.i = Dynamic.centralizer ν`,
  `Dynamic.AdjointIntegralPosition Y.base.model.integralPoints ν`. This is
  `Restricts.adjointIntegralPosition` for `Y.levi`, `Y.f` and `v₀`. The integral points of the
  base model are exactly the rational points fixing `v₀` (`Y.base.points`).
