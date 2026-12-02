# Parabolic geometry of covered standard Levis of GL_r

Module `Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof`,
namespace `Langlands.KazhdanPatterson`.

The theorem `kpLeviParabolicGeometry : KPLeviParabolicGeometryStatement.{u}`
proves the proposition `KPLeviParabolicGeometryStatement` from
`Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements`, with no
additional hypotheses and at an arbitrary universe `u`. Fix a nonarchimedean
local field `F`, `r n : ℕ`, a central two-cocycle `σ` on `GL_r(F)` with values
in the `n`-th roots of unity, local splitting data `D` for the projection
`π : G̃ → GL_r(F)` (which give the cover `G̃ = σ.Extension` its topology), and
`(n : F) ≠ 0`. The four conjuncts are proved by the four theorems
`kpLeviParabolicQuotient_compactSpace`,
`kpStandardUnipotent_isLimitOfCompactSubgroups` (together with
`Aubert.General.isLimitOfCompactSubgroups_subgroupOf`), `kpStandard_projection_continuous`
and `card_eq_of_permutation_conj`, in the stated order.

Throughout, `P_I`, `M_I` and `U_I` are the standard parabolic, Levi and
unipotent radical of `GL_r(F)` of the block shape `kpRootShape r I`, and
`P̃_I`, `M̃_I`, `Ũ_I` are `kpStandardParabolic σ I`, `kpStandardLevi σ I` and
`kpStandardUnipotent σ D hn I`. The first two are the preimages of `P_I` and
`M_I` under `π`; the third is the image of the canonical splitting of `U_I`
from `Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts`.

Bernstein–Zelevinsky describe the standard block Levis of `GL_r` in §2.2 of
*Induced representations of reductive p-adic groups. I*. The proof of
Proposition 2.3 uses compactness modulo the parabolic and the compact-limit
property of its radical (p. 446). Section 2.7 describes association by
permutation of the blocks (p. 447). For the cover, the proof derives compactness
from Iwasawa decomposition and carries the compact-subgroup property through
the radical splitting. The continuous Levi projection uses the block-diagonal
projection and this splitting.

## General lemmas

- `isLimitOfCompactSubgroups_iff` restates
  `Jacquet.Localization.IsLimitOfCompactSubgroups U`, which is phrased with
  compact subsets of the subgroup `U` as a space, in terms of the ambient group:
  every compact subset of the ambient group contained in `U` lies in a compact
  subgroup of the ambient group contained in `U`. The proof transports compact
  sets along the subtype embedding (`Subtype.isCompact_iff`).
- `Aubert.General.isLimitOfCompactSubgroups_subgroupOf`: if `U` is a limit of compact
  subgroups and `L` is closed, then `U ∩ L` (as `U.subgroupOf L`) is a limit of
  compact subgroups of `L`. A compact subgroup `W ≤ U` containing a given
  compact set gives `W ∩ L`, which is compact because `L` is closed.
- `exists_isCompact_subset_image`: for an open surjection `f : X → Y` out of a
  locally compact space, every compact `C ⊆ Y` lies in `f '' L` for some
  compact `L ⊆ X`. Cover `C` by the open images of the interiors of compact
  neighbourhoods of all points, and take the union of finitely many of these
  neighbourhoods.
- `card_eq_of_surjective_of_eq_iff` equates the cardinalities of two finite
  target types when surjections from a common domain induce the same
  equivalence relation on that domain. It constructs a bijection from the
  right inverses given by `Function.surjInv`.

## Compact quotients

`exists_isCompact_leviSubgroup_cover` works in `GL_r(F)`. For `I ⊆ K`, it
gives a compact set `C ⊆ M_K` such that every `m ∈ M_K` has some `c ∈ C` with
`m c⁻¹ ∈ P_I`. Let `lev : P_K → GL_r(F)` be the Levi component, that is,
`leviEmbedding ∘ leviProjection` of the block shape of `K`. It is continuous
(`leviEmbeddingContinuous`, `leviProjectionContinuous`). Then `C` is the image
under `lev` of the integral matrices
`GeneralLinear.Iwasawa.integralRange` lying in `P_K`. This set is compact
because the integral matrices form a compact set
(`GeneralLinear.isCompact_integralRange`) and `P_K` is closed. Given
`m ∈ M_K`, the Iwasawa decomposition
`GeneralLinear.Iwasawa.exists_mul_upperTriangular` gives an integral `k` with
`m k` upper triangular, so `m k ∈ P_I ≤ P_K`. Hence `k⁻¹ = (m k)⁻¹ m ∈ P_K`,
and `c = lev(k⁻¹) ∈ C`. Since `lev` is a homomorphism fixing `m`,
`m c⁻¹ = lev(m k)`. Moreover `lev(m k) = u⁻¹ (m k)`, where `u` is the
unipotent part of `m k` in `U_K ≤ U_I ≤ P_I` (`unipotentSubgroup_kpRootShape_anti`).
So `m c⁻¹ ∈ P_I`.

`kpLeviParabolicQuotient_compactSpace` lifts this to the cover. The group
`GL_r(F)` is locally compact
(`LocalFieldTopology.generalLinear_locallyCompactSpace`). With the topology
`D.topology`, the cover is locally compact (`D.locallyCompactSpace`) and `π`
is an open surjection (`D.isOpenMap_projection`). By
`exists_isCompact_subset_image` there is a compact `L ⊆ G̃` with `C ⊆ π(L)`.
Since `M̃_K` is closed (`kpStandardLevi_isClosed`), `L ∩ M̃_K` is a compact
subset of `M̃_K`. Its image in `(P̃_I ∩ M̃_K) \ M̃_K` is the whole quotient. For
`x ∈ M̃_K`, choose `c ∈ C` for `π(x)` and `y ∈ L` with `π(y) = c`. Then `y`
lies in `M̃_K`, and `π(x y⁻¹) = π(x) c⁻¹ ∈ P_I`, so `x` and `y` lie in the
same coset. The quotient is therefore the continuous image of a compact set.

## Compact-limit radicals

`kpRadicalSplitting σ hn I : U_I →* G̃` is the default element of
`blockUnipotentSplitting` for the block shape of `I`. Its range is
`Ũ_I` by definition (`kpStandardUnipotent_eq_range`). It is continuous for
`D.topology` by `continuous_blockUnipotentSplitting`, and it is a section of
`π` (`projection_kpRadicalSplitting`).

`kpStandardUnipotent_isLimitOfCompactSubgroups` proves that `Ũ_I` is a limit
of compact subgroups of `G̃`. Let `C ⊆ Ũ_I` be compact. Then `π(C)` is a
compact subset of `U_I`, contained in the upper unipotent group
(`unipotentSubgroup_le_upperUnipotent`). By
`GeneralLinear.localField_upperUnipotent_isLimitOfCompactSubgroups` it lies in a
compact subgroup `W` of the upper unipotent group. The image under the
splitting of `W ∩ U_I` is a subgroup of `Ũ_I`. It is compact because `U_I`
is closed (`isClosed_unipotentSubgroup`) and the splitting is continuous, and
it contains `C` because each element of `C` is the splitting of its image.
The second conjunct of the statement then follows from
`Aubert.General.isLimitOfCompactSubgroups_subgroupOf`, with `L = M̃_K` closed.

## Continuous Levi projections

`kpStandard_projection_continuous` proves that the Levi projection of the
decomposition `kpStandard_isSemidirectDecomposition_of_subset`,
`P̃_I ∩ M̃_K = M̃_I ⋉ (Ũ_I ∩ M̃_K)`, is continuous. Let `s` be the splitting of
`U_I`, and for `g ∈ P_I` let `lev g` and `(lev g)⁻¹ g ∈ U_I` be its Levi and
unipotent parts. For `p ∈ P̃_I ∩ M̃_K` define

`f(p) = p · s((lev π(p))⁻¹ π(p))⁻¹`.

`f` is continuous because `π`, `lev`, inversion, multiplication and `s` are
(`D.isTopologicalGroup`, `D.continuous_projection`). Since `π ∘ s` is the
identity, `π(f(p)) = lev π(p) ∈ M_I`, so `f(p) ∈ M̃_I ⊆ M̃_K`
(`kpStandardLevi_mono`). Also `f(p)⁻¹ p = s(...)` lies in `Ũ_I`. By
`IsSemidirectDecomposition.projection_eq_iff` the projection of `p` is
`f(p)`. The projection is therefore continuous.

## Invariance of the number of roots

For `a ≠ b` in `Fin r`, `kpTransvection a b hab` is the elementary matrix
`1 + E_ab` (`Matrix.transvection a b 1`), whose inverse is
`Matrix.transvection a b (-1)`.

- `kpTransvection_mem_leviSubgroup_iff`: `1 + E_ab` lies in the standard Levi
  of a block shape exactly when `a` and `b` lie in the same block. This uses the
  entrywise description `mem_leviSubgroup_iff_blockIndex`.
- `permutation_inv_mul_kpTransvection_mul`: conjugating by a permutation
  matrix, `w⁻¹ (1 + E_ab) w = 1 + E_{w⁻¹a, w⁻¹b}`. This uses
  `GeneralLinear.permutation_conjugate_entry`.

`card_eq_of_permutation_conj` assumes that conjugation by the permutation
matrix of `w` carries `M_J` onto `M_I` in the sense
`y ∈ M_J ↔ w⁻¹ y w ∈ M_I`, and concludes `J.card = I.card`. Applied to the
transvections, the two lemmas show that `a, b` lie in the same block of the
shape of `J` exactly when `w⁻¹a, w⁻¹b` lie in the same block of the shape of
`I`. The block-index maps (`Geometric.blockIndex`) are surjective, so
`card_eq_of_surjective_of_eq_iff` shows that the two shapes have the same
number of blocks. By `BlockShape.cuts_card` and `kpRootShape_cuts`, the number
of blocks of `kpRootShape r I` is one more than `r - 1 - I.card` when `r > 0`.
Since `I.card` and `J.card` are at most `r - 1`, the two counts agree. When
`r = 0` both sets are empty.

In the cover, `KPWeylAssociate σ I J g` gives a permutation `w` with
`π(g)` equal to its permutation matrix. Every `y ∈ GL_r(F)` is `π(x)` for some
`x`. The hypothesis on `g`, rewritten with `mem_kpStandardLevi` and the fact
that `π` is a homomorphism, becomes the hypothesis of
`card_eq_of_permutation_conj`.

## Axioms

`kpLeviParabolicGeometry` depends only on `propext`, `Classical.choice` and
`Quot.sound`.
