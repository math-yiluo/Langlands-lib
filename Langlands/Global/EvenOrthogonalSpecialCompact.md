# Square classes, special maximal compact subgroups and integral subgroups of quasi-split `SO_{2m+2}`

This module, `Langlands.Global.EvenOrthogonalSpecialCompact` (namespace
`Langlands.Global.EvenOrthogonalGroupScheme`), supplies three things that the global
statements about the quasi-split even special orthogonal groups need:

1. an identification of the local matrix model `points m d_u` with the `K_u`-points of the
   global group `evenSO K m d` when the image of `d` in `K_u` equals `d_u a²` and is not
   necessarily `d_u` itself;
2. the property "special maximal compact subgroup adapted to the standard torus and the
   standard minimal parabolic" for subgroups of the local matrix model and of the `K_v`-points
   of `evenSO K m d`;
3. the integral subgroup of `evenSO K m d (K_v)` at a finite place `v`.

It contains definitions and the lemmas that make them usable. It states no theorem about
the existence of special maximal compact subgroups.

Source for the role of these objects: J. Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013),
§2.3, Lemma 2.3.2 (p. 84), where the globalization `π̇` of a square integrable `π` must have a
vector fixed by a special maximal compact subgroup of `Ġ(Ḟ_v)` at every `v` outside the
archimedean places and `u`.

## The matrix model and the global group

`EvenOrthogonal.MatrixModel.points m d` (module
`Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`) is the quasi-split `SO_{2m+2}(L)` of
discriminant `d`. It is the group of `g ∈ GL_{2m+2}(L)` of determinant one preserving the
symmetric form with Gram matrix `gramUnit m d`: `m` hyperbolic pairs on the outer coordinates,
and on the two middle coordinates `mid m`, `mid' m` the binary form `2x² - 2d y²`
(`gramCoeff`). The global group `evenSO K m d` (module `Langlands.Global.EvenOrthogonalGroupScheme`)
is the form-isometry group scheme over the number field `K` with the same Gram matrix.
`soPointsHomeomorph` there identifies `points m d_v` with its `K_v`-points whenever a ring
isomorphism `φ : L ≃+* K_v` carries `d_v` to `d`.

## Square classes

Only the square class of the discriminant matters, but `soPointsHomeomorph` needs the exact
equality `φ d_v = d`. The module bridges this.

- `scaleCoeff m a` and `squareScaling m a` are the diagonal matrix `h_a` with entry `a⁻¹` at
  the coordinate `mid' m` and `1` elsewhere.
- `gramUnit_scale` is the identity `h_aᵀ J_{d a²} h_a = J_d` for the Gram matrices. Only the
  entry at `mid' m` changes, and there `a⁻² · (-2 d a²) = -2d`.
- `squareScaling_conj_mem_points_iff`: `h_a g h_a⁻¹ ∈ points m (d a²)` if and only if
  `g ∈ points m d`.
- `squareClassHomeomorph m d a : points m d ≃ₜ* points m (d a²)` is `g ↦ h_a g h_a⁻¹`. It is a
  topological group isomorphism for any topological field `L` of characteristic different from
  `2`. The helper `conjContinuousMulEquiv` is conjugation by a fixed element as an isomorphism
  of topological groups.

Since `h_a` is diagonal, conjugation by it multiplies the entry `(x, y)` by a unit. It keeps
the zero pattern and the diagonal of every matrix. So `h_a g h_a⁻¹` is block upper triangular,
block lower triangular, block diagonal or block unipotent for a block shape exactly when `g` is
(`isUpper_squareScaling_conj_iff`, `isLower_…`, `isBlockDiagonal_…`, `isUnitDiagonal_…`).
For a monotone labelling, conjugation preserves membership in the block parabolic, opposite
parabolic, Levi, unipotent radical and opposite unipotent radical
(`squareScaling_conj_mem_parabolic_iff` and its four companions). In terms of root groups,
`h_a` rescales the two root groups of each pair of opposite roots by inverse factors.

## The transport to the global group

`scaledPointsHomeomorph i φ hφ hφ' du a hd` is the composite of `squareClassHomeomorph m du a`
with `soPointsHomeomorph`. Here `i` is a place of `K`, `φ : L ≃+* K_i` is a homeomorphism in
both directions, and `hd : φ (d_u a²) = d`. The result is a topological group isomorphism
`points m d_u ≃ₜ* evenSO K m d (K_i)`.

- `affinePointsEquiv_scaledPointsHomeomorph`: the matrix of the image of `g` is the entrywise
  image under `φ` of `h_a g h_a⁻¹`.
- `scaledPointsHomeomorph_mem_parabolic_iff`, `…_levi_iff`, `…_unipotent_iff`: for a flag of
  cuts `c` (`EvenOrthogonal.Cuts m`), the image of `g` lies in the points of the standard
  parabolic subgroup scheme `standardParabolic K m d True c` (respectively its Levi factor or
  unipotent radical) if and only if `g` lies in the block parabolic (Levi, unipotent radical)
  of the labels `SplitBC.cutLabel .sp c.widen`.
- At a finite place `v`, with a `p`-adic field `F` and `eF : F ≃+* K_v`,
  `scaledPointsHomeomorph_mem_standardParabolic_iff`, `…_standardLevi_iff` and
  `…_standardUnipotent_iff` restate this with the local standard parabolic
  `EvenOrthogonal.MatrixModel.standardParabolic F ⟨c, none⟩` and its `M` and `N`. This is the
  standard parabolic of the flag `c` that does not use the wing of a split binary plane.

The comparison thus applies to the flags `⟨c, none⟩`, which exhaust the local standard
flags when the discriminant is nonsquare locally. A wing can appear over a completion
even when there is no global square root. A parabolic defined using such a wing need
not descend to a parabolic over `K`.

## Special maximal compact subgroups

`IsSpecialMaximalCompact F m dv Kv`, for a `p`-adic field `F`, a unit `dv` of `F` and a subgroup
`Kv` of `points m dv`, applies `IsSpecialVertexCompact` to the pullback of `Kv` along
`EvenOrthogonal.MatrixModel.equiv m dv`, the identification of `points m dv` with the rational
points of the reductive group scheme `EvenOrthogonal.MatrixModel.scheme m dv`.
The predicate requires a maximal split torus `i : S → G` and a Bruhat–Tits assignment
`𝔅` with `𝔅.IsAvailableFor` the group, in the sense of Kaletha–Prasad, Definition 4.1.26
with corrections (`Langlands.Geometry.Building.FullValidity.Assignment`). Its datum
must use that torus and the specified apartment `D`. For some `x` in `D` satisfying
`D.IsSpecialApartmentVertex x`, the pullback must equal `D.specialCompactSubgroup x`,
the stabilizer in `G(F)¹` (`Langlands.Geometry.Building.SpecialCompact`).

In addition `BruhatTits.SpecialCompact.SpecialCompactProperties` requires maximality
as a bounded and as a compact subgroup, openness, representatives of the relative
Weyl group and the standard parabolic intersection factorizations (Kaletha–Prasad,
Theorem 4.2.15(1), Renard, Théorème V.5.1(2), (3)). These properties alone do not
certify a special vertex. The pair of torus and cocharacter is the standard one.

- if `dv` is not a square in `F`, `S` is the rank `m` torus of `EvenOrthogonal.MatrixModel.Frame.binary m dv`
  (module `Langlands.Endoscopy.Classical.EvenOrthogonalTorus`). This is the diagonal torus on the
  `m` outer hyperbolic pairs in the standard coordinates. Then `S` is a maximal split torus,
  because the binary plane is anisotropic;
- for every square root `z` of `dv`, `S` is the rank `m + 1` torus of
  `EvenOrthogonal.MatrixModel.Frame.wing m z`. It is the diagonal torus in the basis that splits
  the binary plane into a hyperbolic pair.

In both cases `ν` is the cocharacter `OuterDiagonal.weight` of exponents
`OuterDiagonal.exponent` (`r, r - 1, …, 1` on the first `r` coordinates of the frame, `0` in
the middle, and their negatives in reverse order on the last `r`). It is regular, and its
attracting parabolic is the standard minimal parabolic. The apartment requirement
places the special vertex in the coordinates used for the spherical Satake parameters.

A special maximal compact subgroup adapted to the standard pair exists at every `p`-adic field:
the special points of the apartment of `S` include one in the closure of the chamber of the
standard minimal parabolic, and `G(F)` acts transitively on pairs of an apartment and a chamber
in it. This file does not prove that.

`IsPlaceSpecialMaximalCompact m d v Kv`, for a finite place `v` of `K` and a subgroup `Kv` of
`evenSO K m d (K_v)`, asks `IsSpecialMaximalCompact F m dv` of the pullback of `Kv` along
`soPointsHomeomorph` for every presentation of the completion. That is, for every prime `p`,
every `p`-adic field `F`, every ring isomorphism `eF : F ≃+* K_v` that is a homeomorphism in
both directions, and every unit `dv` of `F` with `eF dv = d`. The quantification over all
presentations makes the property independent of the choice of `F`.

## The integral subgroup

`matrixHom K m d v` sends a `K_v`-point of `evenSO K m d` to its matrix in `GL_{2m+2}(K_v)`.
`integralSubgroup K m d v` is the preimage of
`FiniteAdelicGL.localIntegral K (2m+2) v`, the group `GL_{2m+2}(𝒪_v)` (module
`Langlands.Global.FiniteAdelicGL.LocalFactor`). So it is the stabilizer of the identity lattice
`𝒪_v^{2m+2}`. `mem_integralSubgroup_iff` unfolds membership: the matrix and its inverse have
entries in `𝒪_v`.

When `v ∤ 2` and `d` is a unit at `v`, the Gram matrix `gramUnit m d` lies in
`GL_{2m+2}(𝒪_v)`. The lattice `𝒪_v^{2m+2}` is then self-dual for the form, and its stabilizer
is a hyperspecial maximal compact subgroup. These conditions hold at all but finitely many
finite places. This file does not prove the hyperspecial property.
