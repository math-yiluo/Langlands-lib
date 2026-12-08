# Presentations of the reversal inside segments

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentPresentation`,
namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`. Notation as in
`SegmentStageFamily.md`.

The family `segFamily P c hne` of induced maps (module `SegmentStageFamily`) presents the
unnormalized, respectively the normalized, operator of the reversal inside segments `w =
segmentReversal k` when the families `P_i` present those of the reversals of the segments.

## Changing the target of a family

The target of `segFamily` is the block induction along the reversed refinement
`(segmentBlockShape n k).flatten (segRef' n k)`. That shape equals
`permutedShape (segmentShape n k) w` (`flatten_segRef'`), but the equality is not definitional.
The blocks and parameter maps agree up to this equality (`segInner'_heq`, `segRevParam_heq`).
`castTargetFamily P hB hπ hθ` transports a `MeromorphicFamily` along such equalities. It
keeps the denominator (`castTargetFamily_den`) and the numerators and values as functions on
`GL_N(F)` (`castTargetFamily_num_apply`, `castTargetFamily_value_apply`).

## Values

- `tensorMap_smul_congr`: if `T'_j = a_j • T_j` on the factor spaces, then
  `⊗_j T'_j = (∏_j a_j) • ⊗_j T_j` on the span of products. `stageMap_smul_left`: induced maps
  are linear in the map of the Levi. `meromorphicFamily_value_apply` unfolds a value.
- `segFamily_value_apply`: the value of `segFamily P c hne` at `s` acts on functions as
  `stageMap C₀ (segZ c s) (⊗_i inducedMapExtend ((P i).value (segU c s i)))`.

## The unnormalized operator

`segFamily_isUnnormalized`: if each `P_i` is an unnormalized presentation of the reversal of
segment `i` for the Haar measure `μ` (`IsUnnormalizedPresentation μ Fin.revPerm`), and `hne`
holds, then the transported family is an unnormalized presentation of `w` on the segment shape.
Take the cone constant `∑_i |C_i|` from the cone constants `C_i` of the `P_i`. A parameter `s`
in the convergence cone of `w` has every `segU c s i` in the cone of segment `i`. The inversions
of `w` are the inversions of the reversals inside the segments
(`mem_segmentReversal_inversions_positions`), and the differences `s_a - s_b` inside a segment
are the differences of `segU c s i`. The denominator `∏_i den_i(segU c s i)` is then nonzero,
and `segIntegral` (module `SegmentIntegral`) identifies the intertwining integral with the value
of the family.

## The normalized operator

- `exists_segU_cone`: for any constants `C_i` there is `s` such that each `segU c s i` lies in
  the cone `C_i < Re(u_a - u_b)` for the inversions `(a, b)` of `Fin.revPerm`. Take
  `s(i, a) = -a D` with `D = ∑_i |C_i| + 1`.
- `segDs S ds` assembles Langlands parameters `ds_i` of the segments into parameters of the
  blocks of the segment shape (`segDs_position`). `normalizingNumerator_seg` and
  `normalizingDenominator_seg` factor the normalizing factors of `w` into the products over the
  segments of those of `Fin.revPerm` at `segU c s i`. This holds since `w` inverts exactly the
  pairs inside each segment (`prod_segmentReversal_inversions`), and the factors depend only on
  the differences `s_a - s_b`.
- `seg_tensor_key`, `seg_tensor_relation`, `seg_relation`: scalar relations
  `A_i • num_i = B_i • num⁰_i` between the segment numerators give
  `(∏ A_i) • num = (∏ B_i) • num⁰` for the induced numerators (`tensorMap_smul_congr`,
  `tensorMap_congr`, `stageMap_congr`).
- `segFamily_isNormalized`: if each `P_i` is a normalized presentation of the reversal of
  segment `i` (`IsNormalizedPresentation S a Fin.revPerm`) and `hne` holds, then the transported
  family is a normalized presentation of `w` on the segment shape. The proof takes as data the
  parameters `segDs S ds` and the transported family of the unnormalized presentations `P⁰_i`
  of the segments. That family has a regular point by `exists_segU_cone`, and it is unnormalized
  by `segFamily_isUnnormalized`. The cleared relation is `seg_relation` together with the
  factorization of the normalizing factors.

## Source

Mœglin–Waldspurger (1989), §I.1, p. 607 (the normalized operators `N = r⁻¹ M`) and §I.8,
p. 633 (the operator of the reversal inside segments as the product of those of the segments).
