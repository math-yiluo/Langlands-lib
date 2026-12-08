# The reversal inside segments along a segment parameter

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHolomorphy`, namespace
`Langlands.NormalizedIntertwining.Archimedean.Stages`. Notation as in `SegmentStageFamily.md`
and `SegmentPresentation.md`.

## Segment parameters

- `segBase k i` is the centred vector `(k_i/2 - j)_j` of segment `i`.
- For base vectors `ψ_i : Fin (k_i + 1) → ℂ`, `segParam ψ t` is the parameter of the segment
  shape whose entry at block `a` of segment `i` is `ψ_i(a) + t_i` (`segParam_position`). For
  `ψ = segBase k` it is MW's `λ(t)` (`segmentParameter k t`), definitionally
  (`segmentParameter_eq_segParam`). The map `t ↦ segParam ψ t` is affine
  (`differentiable_segParam`).
- `segCenter ψ i = ψ_i(0)`. With this centre, along `segParam ψ` the determinant twist is `t`
  and the parameter of segment `i` is `ψ_i` (`segZ_segParam`, `segU_segParam`).

## The centred family

Let `P_i` be families for the reversals of the segments with `den_i(ψ_i) ≠ 0`.

- `segCentred_ne`: the induced family with centre `segCenter ψ` has a point where its
  denominator is nonzero, namely `segParam ψ 0`.
- `segCentredFamily P hreg` is `segFamily P (segCenter ψ) _`, transported to the target
  `I(wπ, ws)` of the segment shape by `castTargetFamily`.
- `segCentredFamily_den`, `segCentredFamily_den_ne`: along `segParam ψ` its denominator is the
  constant `∏_i den_i(ψ_i)`, nonzero at every `t`.
- `segCentredFamily_value_apply`: its value at `segParam ψ t` acts on functions as
  `stageMap C₀ t (⊗_i inducedMapExtend ((P i).value (ψ_i)))`, the induced map, with determinant
  twist `t`, of the values of the segments at the `ψ_i`.

## Holomorphy

`segment_isHolomorphicAt`: if the `P_i` are normalized presentations of the reversals of the
segments for `ψ_a` (`IsNormalizedPresentation S a Fin.revPerm`), regular at `ψ_i`, then the
normalized operator of the reversal inside segments, restricted along `segParam ψ`
(`IsRestrictedPresentation (IsNormalizedPresentation S a w (segmentBlocks k π)) (segParam ψ)`),
is holomorphic at every `t`. The centred family is a normalized presentation
(`segFamily_isNormalized`), and it is regular at every `segParam ψ t`. Its pullback along the
affine map `segParam ψ` is therefore a restricted presentation regular at `t`
(`exists_restricted_regular`).

## Source

Mœglin–Waldspurger (1989), §I.8, p. 633, and §I.11, p. 640: along `λ(t)` each segment is
evaluated at its centred parameter, where its normalized operator is holomorphic, and the
twist `t` is common to the segment.
