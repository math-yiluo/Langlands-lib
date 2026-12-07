# The standard parabolic family of `GL_n`

The module `Langlands.Global.GeneralLinearStandardParabolicFamily` builds the Library's general
`StandardParabolicFamily` for the scheme `GL_n` over a number field `F`, which may lie in any
universe (`F : Type u`). It identifies the
standard parabolic, Levi and unipotent subgroups of each block shape with the explicit block
matrix subgroups `B.parabolic`, `B.leviSubgroup` and `B.unipotentSubgroup` of
`Langlands.Group.GL.Blocks`. Points are compared over every `F`-algebra, on adelic points and
on rational points. Results stated for the general family (for example in
`Langlands.Global.AdelicCompactHeightWavePacketGram`) can then be read for `GL_n` in the
block matrix language that the Library's `GL_n` automorphic modules use.

## Mathematical content

In `GL_n` take the diagonal torus `T` and the upper triangular Borel subgroup. A block shape
`B`, that is an ordered list of positive sizes `n_1, …, n_r` with sum `n`, gives the standard
parabolic `P_B` of block upper triangular matrices. Its Levi factor `M_B` consists of the block
diagonal matrices and its unipotent radical `N_B` of the block upper unipotent matrices. In
root language the simple roots of `T` for the upper Borel are `e_a − e_{a+1}`. `P_B` is the
standard parabolic of the subset of simple roots `e_a − e_{a+1}` for which `a` and `a + 1` lie
in the same block. This is the classical description of the parabolic subgroups of `GL_n`
containing the upper triangular matrices.

The general framework selects standard parabolics through a generic cocharacter of a maximal
split torus. Here it is `upperCocharacter F n`, the cocharacter `t ↦ diag(1, t⁻¹, …, t^{-(n-1)})`
with strictly decreasing weights `0, −1, …, −(n − 1)`. Its positive chamber is the upper
triangular one.

## Declarations

- `family F n : StandardParabolicFamily F GLG` is
  `StandardParabolicFamily.ofMaximalSplitTorus`, applied to the connected reductive group
  `GL_n` (`isConnectedReductive_generalLinear`), the diagonal torus (maximal split by
  `isMaximalSplitTorus_diagonalTorus`) and `upperCocharacter F n` (generic by
  `upperCocharacter_generic`). Here `GLG` is `GroupScheme.GeneralLinear.groupScheme (Fin n)`
  over `F`. Two private local instances supply `IsAffine` for the underlying scheme and
  `LocallyOfFiniteType` for its structure morphism, both from the Library's results on `GL_n`.
- `simpleRelativeRoots_eq`: the simple relative roots of the diagonal torus for
  `upperCocharacter F n` are the characters `simpleRootCharacter F a = e_a − e_{a+1}`. This is
  `simpleRelativeRoots_diagonalTorus` together with `upperCocharacter_strictAnti`.
- `blockIndex F n B : StandardIndex F GLG …` is the standard index of the block shape `B`,
  the set `blockSimpleRoots F B` of simple roots inside the blocks of `B`.
- `blockStructure F n B` states that the standard parabolic, standard Levi and standard
  unipotent subgroup functors of `blockSimpleRoots F B` are `blockShapeParabolic B`,
  `blockShapeLevi B` and `blockShapeUnipotent B`. It is extracted from
  `generalLinearStandardParabolic`.
- `range_p_blockIndex`, `range_l_comp_p_blockIndex` and `range_iU_comp_p_blockIndex`: the
  images of the parabolic, of its Levi and of its unipotent radical of `blockIndex F n B` in
  `GL_n` are the subgroup functors `blockShapeParabolic B`, `blockShapeLevi B` and
  `blockShapeUnipotent B`.

### Points over an `F`-algebra

For an `F`-algebra `S` and a point `x` of `GL_n` over `S`, write `[x]` for its invertible
matrix `affinePointsEquiv (Fin n) F S x`.

- `mem_range_p_blockIndex_iff`: `x` lies in the image of the parabolic of `blockIndex F n B`
  if and only if `[x] ∈ B.parabolic S`.
- `mem_range_l_comp_p_blockIndex_iff`: `x` lies in the image of its Levi if and only if
  `[x] ∈ B.leviSubgroup S`.
- `mem_range_iU_comp_p_blockIndex_iff`: `x` lies in the image of its unipotent radical if and
  only if `[x] ∈ B.unipotentSubgroup S`.

Each follows from the corresponding `range_*` equality and
`mem_ofMatrixSubgroups_affinePoints_iff`. Its side condition, that the block matrix subgroups
are preserved by base change along algebra maps, comes from `map_mem_blockParabolicSubgroup`,
`map_mem_blockLeviSubgroup` and `map_mem_blockUnipotentSubgroup`.

### Adelic points

The algebra `S` is now the adeles `𝔸_F`. Matrices are read through
`GeneralLinearGroupPoints.adelicHomeomorph F n`, which takes adelic points of `GL_n` to
`GL_n(𝔸_F)`.

- `mem_range_map_p_blockIndex_iff`: an adelic point lies in the image of the adelic points of
  the parabolic of `blockIndex F n B` if and only if its matrix is block upper triangular.
- `mem_range_map_l_comp_p_blockIndex_iff`: the same for the Levi and block diagonal matrices.
- `mem_adelicPoints_unipotent_blockIndex_iff`: an adelic point lies in the adelic points of the
  unipotent radical if and only if its matrix is block upper unipotent.

### Rational points and the cosets `P(F) \ GL_n(F)`

- `RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv F n` identifies rational group points
  inside the adelic group with `GL_n(F)`. Its compatibility with the principal embedding is
  `RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv`.
- `mem_parabolicRationalSubgroup_blockIndex_iff`: a rational point lies in the rational points
  of the parabolic of `blockIndex F n B` if and only if its matrix lies in `B.parabolic F`.
  The proof uses the naturality `AdelicGroupPoints.rational_naturality` of the principal
  embedding along the parabolic's inclusion, and the point criterion over the algebra `F`.
- `parabolicCosetsEquiv B`: the coset space
  `AdelicGroupPoints.ParabolicRationalCosets F ((family F n).p (blockIndex F n B))` of the
  general framework is equivalent to `Quotient (QuotientGroup.rightRel (B.parabolic F))`, the
  right cosets `P_B(F) γ` of the block upper triangular rational matrices. The equivalence is
  induced by `RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv`.

The coset part follows the same comparison that the module
`Langlands.Global.Factors.CuspidalPairSchemeSeries` makes for the parabolic scheme
`blockParabolicScheme` of two blocks. Here it is made for the general family and an arbitrary
block shape.

## Provenance

The construction and the comparisons are internal to the Library. They combine
`StandardParabolicFamily.ofMaximalSplitTorus`, the description of the standard parabolics of
`GL_n` in `generalLinearStandardParabolic`, and the comparisons between scheme points and
matrices in `Langlands.GroupScheme.Dynamic.GeneralLinear`,
`Langlands.GroupScheme.GeneralLinearBlockLeviProjection`, `Langlands.Global.AdelicGroupPoints`
and `Langlands.Global.AdelicGroupPointTopology`. The mathematics, that the standard parabolic
subgroups of `GL_n` for the upper triangular Borel are the block upper triangular subgroups
with block diagonal Levi factors and block upper unipotent radicals, is classical.
