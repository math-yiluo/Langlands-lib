# The rotation of the standard chamber of the diagonal apartment of `GL_N`

Module `Langlands.Geometry.Building.DepthZero.GeneralLinear.Rotation`, namespace
`Langlands.Geometry.Building.GeneralLinearParahoric` (one lemma in
`Langlands.Geometry.Building.AffineRootSystem`).

For apartment data `A : KPApartmentData (diagTorus F N) (localFieldOrder F)` over a
nonarchimedean local field `F`, with the root values `c_{kl}(x) = rootValue A x k l` of
`Langlands.Geometry.Building.DepthZero.GeneralLinear.Valuation`, this module constructs the
standard chamber of the apartment and an element `τ` of the normalizer of the diagonal torus
that maps the chamber onto itself, permutes its `N` vertices cyclically and has determinant of
order one. This is the generator of the length-zero part of the Iwahori–Weyl group of `GL_N`
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University Press, 2023,
§15.1, literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`).

## Faces that are points

- `AffineRootSystem.isFaceOf_singleton_facet_iff`: for any set of affine functions `Ψ`, `{x}` is
  a face of the facet of `z` exactly when `x` is a vertex lying in the closure of that facet.
  The forward direction uses that `{x}` is the facet of `x` and `facetClosure_eq_of_facetRel`.

## Monomial points and their action on root values

- `torusNormalizer d`: the diagonal point `diag(d)` as a point of the normalizer of the diagonal
  torus (it centralizes the torus); `weylAction_torusNormalizer`: it acts trivially on
  characters.
- `monomialNormalizer w d = P_w · diag(d)`, with `P_w e_b = e_{w b}` the point
  `GeneralLinear.permNormalizer F w`; `weylAction_monomialNormalizer_inv`: its inverse acts on
  characters as `GeneralLinear.permutationAction` of `w⁻¹`; `permutationAction_rootCharacter`:
  the permutation action sends `e_k − e_l` to `e_{w k} − e_{w l}`.
- `toMatrixGL_permNormalizer`, `toMatrixGL_monomialNormalizer`: the matrices are
  `permGL w⁻¹` and `permGL w⁻¹ · diagGL d` (`permGL σ` is Mathlib's permutation matrix of `σ`,
  so `permGL w⁻¹` sends `e_b` to `e_{w b}`).
- `monomialNormalizer_inv_conj_transvectionPoint`:
  `(P_w diag(d))⁻¹ (1 + t E_{kl}) P_w diag(d) = 1 + d_{k'}⁻¹ t d_{l'} E_{k'l'}` with
  `k' = w⁻¹ k`, `l' = w⁻¹ l`.
- `rootValue_monomialNormalizer_smul`:
  `c_{kl}(P_w diag(d) · x) = c_{w⁻¹k, w⁻¹l}(x) + ord d_{w⁻¹l} − ord d_{w⁻¹k}`. The proof
  unfolds the action on valuations (`KPApartmentData.val_smul`,
  `RootFunctionFamily.smul_apply`), conjugates the transvection back and reads off its value
  with `val_transvectionPoint`.

## Coordinates

- `coordPoint A z`: a point with `c_{kl} = z_k − z_l` (it exists by
  `exists_rootValue_eq_sub_of` and is unique by `eq_of_rootValue_eq`); `rootValue_coordPoint`,
  `eq_coordPoint_of`, `coordPoint_eq_coordPoint`.
- `monomialNormalizer_smul_coordPoint`: `P_w diag(d)` sends the point with coordinates `z` to the
  point with coordinates `k ↦ z_{w⁻¹ k} − ord d_{w⁻¹ k}`.

## The rotation

- `rotationDiag F N = (1, …, 1, ϖ)` with `ϖ = SplitTorusValuation.uniformizerUnit F`;
  `localFieldOrder_rotationDiag`: its orders are `(0, …, 0, 1)`.
- `rotation F N = P_w diag(1, …, 1, ϖ)` with `w = finRotate N` (`k ↦ k + 1 mod N`);
  `coe_finRotate_inv` computes `w⁻¹`.
- `rotation_smul_coordPoint`: the coordinates of `τ x` are `z'_k = z_{k−1}` for `k ≠ 0` and
  `z'_0 = z_{N−1} − 1`.

## Vertices

- `vertexCoord j = (0, …, 0, 1, …, 1)` (`j` zeros) and `vertex A j = coordPoint A (vertexCoord j)`.
- `rotation_smul_vertex`: `τ · vertex j = vertex (j + 1)` for `j < N`; `vertex_self`:
  `vertex N = vertex 0`; hence `rotation_pow_smul_vertex_zero` (`τ^j · vertex 0 = vertex j` for
  `j ≤ N`) and `rotation_pow_self_smul_vertex_zero` (`τ^N · vertex 0 = vertex 0`).
- `vertex_injOn`: `vertex 0, …, vertex (N − 1)` are distinct (compare `c_{i, N−1}`).
- `rotation_zpow_smul_vertex_zero`: `τ^c · vertex 0 = vertex (c mod N)` for `c ∈ ℤ`, writing
  `c = (c mod N) + N ⌊c/N⌋` and using that `τ^N` lies in the stabilizer of `vertex 0`;
  `rotation_zpow_smul_vertex_zero_eq_iff`: `τ^a · vertex 0 = τ^b · vertex 0` exactly when `N`
  divides `a − b`.

## The standard alcove and chamber

- `IsStdAlcove A x`: `0 < c_{kl}(x) < 1` for all `l < k`.
- `sign_add_intCast_eq_of_mem_Ioo`, `sign_add_intCast_of_mem_Icc`, `rootValue_add_intCast_eq_neg`:
  sign computations for the affine roots `c_{kl} + m` (`affineRoot_apply_eq`).
- `facetRel_of_isStdAlcove`: two points of the open alcove lie in the same facet.
- `mem_facetClosure_iff_of_isStdAlcove`: the closure of that facet is the closed alcove
  `0 ≤ c_{kl} ≤ 1` (`l < k`); the forward direction uses the affine roots `c_{kl}` and
  `c_{kl} − 1`.
- `forall_affineRoot_ne_zero_of_isStdAlcove`: a point of the open alcove lies on no root
  hyperplane (`forall_affineRoot_ne_zero_iff`).
- `stdPoint A`, with coordinates `k/(N + 1)`, lies in the open alcove (`isStdAlcove_stdPoint`);
  `stdChamber A` is its facet, a chamber (`isChamber_stdChamber`).
- `rotation_smul_stdPoint`, `isStdAlcove_rotation_smul_stdPoint`: `τ · stdPoint` has
  coordinates `(−2, 0, 1, …, N − 2)/(N + 1)` and lies in the open alcove; hence
  `rotation_smul_stdChamber`: `τ · stdChamber = stdChamber`, by
  `AffineRootSystem.image_facet` for the root-preserving map
  `A.normalizerAffineEquiv τ` (`KPApartmentData.normalizerAffineEquiv_mem_rootStabilizer`).
- `rotation_smul_stdPoint_ne`: for `N ≥ 2`, `τ` moves `stdPoint` (compare `c_{10}`: `2/(N+1)`
  against `1/(N+1)`).
- `isVertex_vertex`, `vertex_mem_facetClosure_stdPoint`: each `vertex j` is a vertex in the
  closed alcove (`isVertex_iff`).
- `isFaceOf_stdChamber_iff`: for `N ≥ 1`, **the vertices of the standard chamber (the points
  `x` with `{x}` a face) are exactly `vertex 0, …, vertex (N − 1)`.** Conversely to the above, a
  vertex `x` of the closed alcove has integer coordinates `y_p = c_{p0}(x) ∈ {0, 1}`,
  nondecreasing in `p`, so `y = vertexCoord j₀` for the least `j₀` with `y_p = 1` for all
  `p ≥ j₀` (`Nat.find`); `j₀ = N` gives `vertex N = vertex 0`.
- `setOf_isFaceOf_stdChamber`: for `N ≥ 1` the vertices of the standard chamber are the points
  `τ^a · vertex 0`, `a ∈ ℤ`.

## The determinant

- `prod_rotationDiag`, `fieldOrderUnits_det_permGL`, `fieldOrderUnits_det_rotation`: for
  `N ≥ 1`, `ord(det τ) = 1`: the permutation matrix has determinant `±1`
  (`Matrix.det_permutation`), of order zero since its square is `1`, and
  `det diag(1, …, 1, ϖ) = ϖ` has order one
  (`SplitTorusValuation.fieldOrderUnits_uniformizerUnit`).
