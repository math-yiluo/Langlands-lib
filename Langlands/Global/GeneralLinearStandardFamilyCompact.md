# The standard compact subgroup for the standard parabolic family of `GL_n`

The module `Langlands.Global.GeneralLinearStandardFamilyCompact` verifies, for the standard
parabolic family `GeneralLinearStandardFamily.family F n` of `GL_n` over a number field `F` in
any universe (module `Langlands.Global.GeneralLinearStandardParabolicFamily`), the three hypotheses on a
compact subgroup `K` of `GL_n(𝔸_F)` that general results about a `StandardParabolicFamily`
use. An example is `exists_integral_compactHeightWavePacketGram` in
`Langlands.Global.AdelicCompactHeightWavePacketGram`. For each standard parabolic `P` the
compact subgroup must be an Iwasawa subgroup, `P(𝔸) K = GL_n(𝔸)`. It must be a maximal compact
subgroup of `GL_n(𝔸)`. And for each standard Levi `M` the intersection `K ∩ M(𝔸)` must be a
maximal compact subgroup of `M(𝔸)`.

## Mathematical content

The compact subgroup is the standard one,
`K = ∏_v K_v` with `K_v = O(n)` at real places, `K_v = U(n)` at complex places and
`K_v = GL_n(𝒪_v)` at finite places. In the Library it is `standardCompact F n`
(`Langlands.Global.AdelicGLStandardCompact`) on the matrix group `GL_n(𝔸_F)`, and
`AdelicBlockEisensteinGeometry.standardCompactPoints F n` on the adelic points of the group
scheme `GL_n`, which are compared with matrices through
`GeneralLinearGroupPoints.adelicHomeomorph F n`.

The standard parabolics of the family are the block upper triangular subgroups `P_B` of block
shapes `B = (n_1, …, n_r)`, with block diagonal Levi factor `M_B ≅ ∏_i GL_{n_i}`.

1. *Iwasawa decomposition.* Every `g ∈ GL_n(𝔸)` is `g = b k` with `b` upper triangular and
   `k ∈ K`. The Library proves this as `exists_isStandardIwasawaFactorization`, used for block
   parabolics in `AdelicBlockScalarSections.exists_parabolic_mul_standardCompact`. An upper
   triangular matrix is block upper triangular, so `P_B(𝔸) K = GL_n(𝔸)` for every `B`.
2. *Maximality.* `K` is a maximal compact subgroup of `GL_n(𝔸)`
   (`AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact`).
3. *Levi.* A block diagonal matrix `diag(m_1, …, m_r)` lies in `K` exactly when every block
   `m_i` lies in the standard compact subgroup `K^{(n_i)}` of `GL_{n_i}(𝔸)`. At an archimedean
   place a block diagonal matrix is orthogonal or unitary exactly when its blocks are. At a
   finite place it lies in `GL_n(𝒪_v)` exactly when its blocks lie in `GL_{n_i}(𝒪_v)`, because
   the entries of the matrix and of its inverse are those of the blocks and of their inverses,
   together with zeros. So `K ∩ M_B(𝔸)` corresponds to `∏_i K^{(n_i)}` under
   `M_B(𝔸) ≅ ∏_i GL_{n_i}(𝔸)`. A product of maximal compact subgroups is maximal compact in the
   product: if `L ⊇ ∏_i D_i` is compact, then each coordinate projection of `L` is a compact
   subgroup containing `D_i`, hence equal to `D_i`, and so `L ⊆ ∏_i D_i`.

## Declarations

Two private local instances supply `IsAffine` and `LocallyOfFiniteType` for the scheme
`GL_n`, as in `Langlands.Global.GeneralLinearStandardParabolicFamily`.

### Standard indices

- `exists_blockIndex_eq F n Q`: every standard index `Q` of `family F n` is `blockIndex F n B`
  for some block shape `B`. Indices are subsets of the simple relative roots. The last clause
  of `generalLinearStandardParabolic` says that each such subset is the set of simple roots
  inside the blocks of some block shape.

### Block diagonal matrices and the standard compact subgroup

Here `B` is a block shape of size `n`, `FullLevi F B` is the product `∏_i GL_{n_i}(𝔸_F)` and
`B.leviEmbedding R` is the block diagonal embedding over a ring `R`.

- `leviEmbedding_mem_standardIntegral`: if every block of a finite adelic block diagonal matrix
  lies in `FiniteAdelicGL.standardIntegral F n_i`, then the matrix lies in
  `FiniteAdelicGL.standardIntegral F n`. The entries of the matrix and of its inverse (the
  block diagonal matrix of the inverse blocks) are block entries or zero. A private lemma
  `leviEmbedding_apply_mem` records this entrywise fact for any set of ring elements that
  contains `0`.
- `leviEmbedding_mem_standardInfiniteCompact`: the same at the archimedean places, for
  `standardInfiniteCompact` (orthogonal at real places, unitary at complex places, through
  `mem_standardInfiniteCompact_iff`). Two private lemmas show that the coordinate ring maps
  commute with the block diagonal embedding (`mapMatrix_leviEmbedding`) and that a reindexed
  block diagonal matrix of unitary blocks is unitary (`unitary_reindex_blockDiagonal`).
- `leviEmbedding_mem_standardCompact_iff`: an adelic block diagonal matrix lies in
  `standardCompact F n` if and only if every block lies in `standardCompact F n_i`. The forward
  direction is `AdelicBlockParabolic.leviProjection_mem_standardCompact`. The converse combines
  the two previous items through `mem_standardCompact_iff` and the compatibility of the block
  diagonal embedding with the archimedean and finite components
  (`AdelicBlockParabolic.infinite_leviInParabolic`, `finite_leviInParabolic`).
- `standardLeviCompact F B`: the subgroup `∏_i standardCompact F n_i` of `FullLevi F B`.
- `CompactIwasawa.isMaximalCompact_pi`: for groups `X i` with subgroups `D i`, each maximal compact in the
  sense of `CompactIwasawa.IsMaximalCompact`, the product `Subgroup.pi univ D` is maximal
  compact. The proof is the projection argument above; an element of `D i` is placed in the
  product by `Function.update 1 i`.
- `isMaximalCompact_standardLeviCompact`: `standardLeviCompact F B` is maximal compact, from
  `CompactIwasawa.isMaximalCompact_pi` and `isMaximalCompact_standardCompact` for each block.
- `isMaximalCompact_comap`: let `ψ : X →* Y` be a continuous surjective homomorphism of
  topological groups and `D` a maximal compact subgroup of `Y` whose preimage `ψ⁻¹(D)` is
  compact. Then `ψ⁻¹(D)` is maximal compact. If `L ⊇ ψ⁻¹(D)` is compact, then `ψ(L)` is compact
  and contains `D` by surjectivity, so `ψ(L) = D` and `L ⊆ ψ⁻¹(D)`.

### The compact hypotheses for the family

Write `K` for `AdelicBlockEisensteinGeometry.standardCompactPoints F n`.

- `isIwasawaCompact_p_blockIndex F n B`:
  `IsIwasawaCompact ((family F n).p (blockIndex F n B)) K`. Compactness is that of
  `isIwasawaCompact_blockParabolic`. For the covering, factor the matrix of an adelic point as
  `b k` by `exists_parabolic_mul_standardCompact`. The point with matrix `b` lies in the image
  of the parabolic by `mem_range_map_p_blockIndex_iff`, and the point with matrix `k` lies in
  `K`.
- `isIwasawaCompact_p F n Q`: the same for every standard index `Q`, by
  `exists_blockIndex_eq`.
- `AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact`: `IsMaximalCompactSubgroup F GLG K`.
- `leviPointsHom B`: the homomorphism from the adelic points of the standard Levi
  `(family F n).M (blockIndex F n B)` to `FullLevi F B`. It sends `x` to the tuple of diagonal
  blocks of the matrix of its image in `GL_n(𝔸)`. This image is block diagonal by
  `mem_range_map_l_comp_p_blockIndex_iff`, and the blocks are read off by
  `(B.leviEquiv (Adeles F)).symm`.
- `leviEmbedding_leviPointsHom`: the block diagonal matrix of `leviPointsHom B x` is the matrix
  of the image of `x` in `GL_n(𝔸)`.
- `continuous_leviPointsHom` and `surjective_leviPointsHom`: `leviPointsHom B` is continuous
  (through `B.leviEquivContinuous`) and surjective. Every block diagonal matrix is the matrix
  of a point of the Levi, by `mem_range_map_l_comp_p_blockIndex_iff`.
- `comap_standardCompactPoints_eq`: the preimage of `K` in the adelic points of the Levi is the
  preimage of `standardLeviCompact F B` under `leviPointsHom B`. This is
  `leviEmbedding_mem_standardCompact_iff`.
- `isMaximalCompactSubgroup_levi_blockIndex F n B`: the preimage of `K` in the adelic points
  of the standard Levi of `blockIndex F n B` is a maximal compact subgroup of those adelic
  points. It is compact because the adelic points of the Levi embed as a closed subgroup
  (`AdelicGroupPoints.isClosedEmbedding_map`, with the closed immersion of the Levi into the
  parabolic and of the parabolic into `GL_n`, from `(family F n).isCompatible`). It is maximal
  by `isMaximalCompact_comap` applied to `leviPointsHom B` and
  `isMaximalCompact_standardLeviCompact`.
- `isMaximalCompactSubgroup_levi F n Q`: the same for every standard index `Q`, by
  `exists_blockIndex_eq`.

## Provenance

The Iwasawa decomposition `GL_n(𝔸) = B(𝔸) K` and the maximality of `K` are Library results
(`exists_isStandardIwasawaFactorization`, `isMaximalCompactSubgroup_generalLinear`). The
remaining statements are elementary facts about block diagonal matrices and products of
compact groups, proved here.
