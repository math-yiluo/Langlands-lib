# The uniform Jacquet module of a segment socle for a step of either sign

The module `KPSegmentSocleUniformJacquet` computes the uniform Jacquet module of a segment
socle for a segment of positive step. This module proves the same results for every nonzero
step. Only one ingredient depends on the sign of the step: the geometric eigenvalues of a
lifted scalar power on the members of the segment.

## Eigenvalues of a lifted scalar power

Setting (section `Eigenvalues`): `F` is a nonarchimedean local field, `A` a countable abelian
group, `G r` central 2-cocycles on `GL_r(F)` with values in `A`, `D r` local splitting data and
`ε` a faithful character of `A`. `Δ` is a segment (`KPSegment`) with base `ρ` on the cover of
`GL_{r₀}(F)`, step `s = Δ.exponent` and start `a`. Its member at the index `j` is
`Δ.member j = ρ ν ^ (s (a + j))`. The exponent `e ≠ 0` satisfies `x ^ e = 1` for every `x ∈ A`,
and `coverScalarPower (G r₀) e b` is the lift of the scalar matrix of `b ∈ Fˣ`, raised to the
power `e`. The base `ρ` is irreducible. The absolute value is the normalized absolute value
`LocalField.residueNormalizedAbsoluteValue`.

- `KPSegment.exists_geometric_scalarPower_eigenvalues_of_neg`: if `s < 0` and `|b| > 1`, there
  are a nonzero complex number `α` and a real number `0 < β < 1` such that the lifted scalar
  power of `b` acts on every vector of the `j`th member by `α β ^ j`, for every `j`.
- `KPSegment.exists_geometric_scalarPower_eigenvalues_of_ne_zero`: if `s ≠ 0`, there exist
  `b ∈ Fˣ`, a nonzero `α` and a real `0 < β < 1` with the same property.

Proof of the first: let `χ` be the central character of `ρ`
(`exists_centralCharacter_of_irreducible_localCover`) and let `z` be the central element
`coverScalarPower (G r₀) e b`. Its image in `GL_{r₀}(F)` is the scalar matrix of `b ^ e`, so
the absolute value of its determinant is `x = (|b| ^ e) ^ {r₀} > 1`. The element `z` acts on
`ρ ν ^ (s (a + j))` by `χ(z) x ^ (s (a + j)) = α β ^ j` with `α = χ(z) x ^ (s a)` and
`β = x ^ s`, and `β < 1` because `x > 1` and `s < 0`. The second takes a scalar `b` with
`|b| < 1` (`exists_scalar_abs_lt_one`). For `s > 0` it applies the Library's
`KPSegment.exists_geometric_scalarPower_eigenvalues` to `b`, and for `s < 0` it applies the
first result to `b⁻¹`.

## The socle computation

Setting: `F` is a nonarchimedean local field, `[NeZero n]`, `(n : F) ≠ 0`, and every `n`-th
root of unity `x` satisfies `x ^ n = 1` (`hA`). The covers are
`G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, for central 2-cocycles `K s`
with values in the `n`-th roots of unity, a pairing `H` and an integer `c`, with splitting data
`D s` and a faithful coefficient character `ε`. `Δ` is a segment of these covers with
`Δ.exponent ≠ 0` and irreducible base. `m` is a comparison of the block Levi cocycle of the
uniform shape `Δ.shape` with `G (deg Δ)`, `ω` a character of the centre of `G (deg Δ)`, and `τ`
a metaplectic tensor product (`IsGenuineMetaplecticTensorProduct`) of the family `Δ.factors`
for `m` and `ω` on the covered Levi of `Δ.shape`.

- `KPSegment.exists_blockScalarStandard_of_ne_zero` gives `α ≠ 0`, a real `0 < β < 1` and
  central elements `zC i` of the uniform covered standard Levi (the transported lifted block
  scalar powers of block `i`). `zC i` acts on the word `kpUniformWord … e` of the pulled-back
  tensor by `α β ^ (e i)`, and it commutes with the covered standard Levi of every adjacent
  merge of blocks `k`, `k + 1` with `i ∉ {k, k + 1}`. The proof is that of the Library's
  `KPSegment.exists_blockScalarStandard`, with the eigenvalues of
  `KPSegment.exists_geometric_scalarPower_eigenvalues_of_ne_zero`.
- `KPSegment.socle_uniformJacquet_nonempty_equiv_of_ne_zero` assumes in addition that the base
  is quasicuspidal (`IsKPQuasicuspidal`). It also assumes that for every `k` with
  `k + 1 < b - a + 1` the relative induction `kpLeviInduction` of the pullback of `τ` to the
  uniform root-subset Levi, to the covered standard Levi of the merge of blocks `k` and `k + 1`,
  is not irreducible. Then for every strong socle `Z` (`Classification.IsIrreducibleSocle`) of
  the normalized induction `kpNormalizedInduction` of `τ`, the normalized Jacquet module
  `kpNormalizedJacquet` of `Z` along `Δ.shape` is equivalent to `τ`. The proof is that of the
  Library's `KPSegment.socle_uniformJacquet_nonempty_equiv`, with the central elements of
  `KPSegment.exists_blockScalarStandard_of_ne_zero`: it applies
  `kpUniformSocle_jacquet_nonempty_equiv`, whose hypotheses do not depend on the sign of the
  step.

## Origin

This is the full-word part of Kaplan, Lapid and Zou, Proposition 7.2 (doi:10.1090/ert/659), for
`Z(Δ)`. A segment of negative step `-s₀` lists the members of a segment of step `s₀` in
decreasing order. The full-word formula for such a segment describes the head `L(Δ)` of
Proposition 7.2: by the Library's `kpSegmentSocleHead`, `L(Δ)` is the socle of the induction of
the decreasing family. Eigenvalue separation by central elements is internal to the Library.
