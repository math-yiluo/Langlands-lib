# Archimedean components of the two-block Jacquet data

The module compares the global archimedean two-block data of
[CuspidalPairEisensteinArchimedeanJacquetStatement](CuspidalPairEisensteinArchimedeanJacquetStatement.md)
with the local data of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md),
place by place. Its main result is `jacquetIntegrand_placeProduct`: the global Jacquet integrand
of a product of local functions is the product of the local Jacquet integrands at the
components of the archimedean matrix. All declarations are in the namespace
`Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet`.

## Components

- `realPlaceHom v` and `complexPlaceHom w` are the ring homomorphisms
  `InfiniteAdeleRing F → ℝ` and `InfiniteAdeleRing F → ℂ`. Each is the coordinate at the real
  place `v`, or the complex place `w`, of `InfiniteAdeleRing.ringEquiv_mixedSpace F`.
  `realComponent_eq_map` and `complexComponent_eq_map` identify the group components
  `realComponent` and `complexComponent` of
  [CuspidalPairEisensteinArchimedeanJacquetComparison](CuspidalPairEisensteinArchimedeanJacquetComparison.md)
  with the entrywise images under these homomorphisms. Both components are multiplicative.
- `realMatrixComponent v X` and `complexMatrixComponent w X` are the entrywise images of a
  rectangular archimedean matrix, and `realLevi r t v m` and `complexLevi r t w m` the
  blockwise images of an archimedean Levi element.
- The components commute with the block Weyl representative and with the exchanged radical
  (`realComponent_openCellWeyl`, `realComponent_openCellUnipotent` and their complex forms).
  The proofs use the naturality lemmas `Oneplace.map_reindex`, `Oneplace.map_blockWeyl`,
  `Oneplace.map_intertwiningUnipotent` and `Oneplace.infinite_eq_map`. They also commute with
  the Levi embedding (`realComponent_leviEmbedding`). They carry the unipotent radical to
  the local unipotent subgroup (`map_mem_unipotentSubgroup`) and the standard compact subgroup
  to the unitary groups (`realComponent_mem_unitaryCompact`).
- `assemble n a b` builds an archimedean matrix group element from local ones, and
  `ext_components`, `mem_parabolic_of_components` and
  `mem_standardInfiniteCompact_of_components` recover elements, parabolic membership and
  compact membership from the components.

## Norms and the modulus

`norm_realPlaceHom` and `norm_complexPlaceHom` identify the norms of the local coordinates
with the absolute values at the places. The proofs use the isometries
`InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal` and
`isometry_extensionEmbedding`. With `InfinitePlace.prod_eq_prod_mul_prod` and the
multiplicities `mult_isReal` and `mult_isComplex`, `infiniteDeterminantNorm_eq_prod` writes
the archimedean determinant norm as
\(\prod_v |\det g_v|_{\mathbb R}\prod_w|\det g_w|_{\mathbb C}\) with
\(|x|_{\mathbb C}=\|x\|^2\) (`LocalJacquet.normalizedAbs`). Consequently
`leviCharacter_leviPair_one` writes the global modulus of \(P\) at an archimedean Levi
element with identity finite component as the product of the local moduli
`LocalJacquet.leviModulus`, and `leviHalfCharacter_leviPair_one` does the same for its
positive square root.

## Height

`localParabolicFactor_exists` is the Iwasawa decomposition \(g=pk\) of
\(\mathrm{GL}_N(K)\) with \(p\) in the block parabolic and \(k\) unitary. It is derived
from `Langlands.LinearAlgebra.TriangularUnitary.exists_upperTriangular_mul_unitary`. So the
local `LocalJacquet.heightPower` is given by the factorization chosen in its definition
(`localHeightPower_eq_choose`). `heightPower_ofInfinite` proves
\[
H\bigl(\iota(g)\bigr)^s=\prod_v H_v(g_v)^s\prod_w H_w(g_w)^s
\]
for \(g\in\mathrm{GL}_N(F_\infty)\) and its image \(\iota(g)\) with identity finite component
(`AdelicGL.ofInfinite`). The local factorizations \(g_v=p_vk_v\) are assembled into a global
factorization \(pk\) with \(p\) in the archimedean parabolic and \(k\) in the standard maximal
compact subgroup. The published `CuspidalPairEisenstein.heightPower_eq` evaluates the global
height at this factorization; the modulus factors by `leviCharacter_leviPair_one`, and
\(\exp\) and \(\log\) turn the product into a product of local heights.

## Phase and integrand

`localPhase_real` and `localPhase_complex` identify the superdiagonal sum of the local
exchanged radical with the local coordinate of the corner entry \(X_{t,0}\).
`character_archimedean` writes the value of a standard additive character \(\psi\) at an
adele \((x,0)\) with vanishing finite part as
\(\prod_v\psi_{a_v}(x_v)\prod_w\psi_{a_w}(x_w)\). Here \(a_v\), \(a_w\) are additive components
of `CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ`, and \(\psi_a\) is
`realScaledCharacter a` or `complexScaledCharacter a`. The proof splits \(x\) into its place
components, uses additivity (`addChar_map_sum`), and applies the defining identities of
`IsRealAdditiveComponent` and `IsComplexAdditiveComponent`.

`jacquetIntegrand_placeProduct` then unfolds the global and local `jacquetIntegrand`. The
group element \(w\,u'(X)\) has components \(w\,u'(X_v)\) (`realComponent_openCell`). The height
factors by `heightPower_ofInfinite`, the phase by `CuspidalPairEisenstein.openCellUnipotent_superdiagonal_sum` and
`character_archimedean`, and complex conjugation is multiplicative. Hence
\[
J_\psi(f,s,X)=\prod_v J_{\psi_{a_v}}(f_v,s,X_v)\prod_w J_{\psi_{a_w}}(f_w,s,X_w)
\]
for \(f=\) `placeProduct (r + t + 2) fR fC`.

The module contains definitions and theorems and states no new proposition.
