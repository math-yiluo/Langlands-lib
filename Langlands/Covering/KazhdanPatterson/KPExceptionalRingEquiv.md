# Exceptional data and Whittaker functionals over isomorphic fields

This module is an internal tool. It shows that the conclusion of Kazhdan and
Patterson, *Metaplectic forms*, §II.2, Corollary II.2.6 (p. 127), at a fixed
cover, in the form `KPExceptionalWhittakerExistenceAtCover`, passes along an
isomorphism of covers that lies over a ring isomorphism of local fields. The
paper leaves this transport implicit. The statements are formal consequences of
the definitions in `Langlands.Covering.KazhdanPatterson` together with
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesRingEquiv` and
`Langlands.LocalField.RingEquivTransport`. No source is cited for them.

Throughout, `e : F ≃+* F'` is a ring isomorphism of fields and
`Φ : σ.Extension ≃* σ'.Extension` is an isomorphism of covers of `GL_r` lying
over `GL_r(e)` (`hΦ`) and over an isomorphism `μ : A ≃* A'` of the coefficient
groups, `Φ (inl σ a) = inl σ' (μ a)` (`hΦinl`). The torus cocycles are the
Kazhdan–Patterson pairings `torusPairing H c` and `torusPairing H' c` (`hσ`,
`hσ'`), and the symbols are compatible: `H' (e x) (e y) = μ (H x y)` (`hH`).

## Sections on diagonal powers

- `torusPairing_ringEquiv`: under `hH`, the pairing at `F'` evaluated at
  entrywise images under `e` is `μ` of the pairing at `F`.
- `map_sectionMap_diagonalUnits`: `Φ` of the section at `diag(t)` is
  `inl σ' b * sectionMap σ' (diag(e t))` for some coefficient `b`, because both
  sides lie over `diag(e t)`.
- `map_sectionMap_diagonalUnits_pow`: by induction on `k`,
  `Φ (sectionMap σ (diag(t^k))) = inl σ' (b^k) * sectionMap σ' (diag((e t)^k))`.
  The step uses `sectionMap_mul` on both sides, the central position of the
  coefficients, and `torusPairing_ringEquiv` to match the cocycle values
  `σ (diag(t^k), diag(t))` and `σ' (diag((e t)^k), diag(e t))`.
- `map_sectionMap_diagonalUnits_pow_of_exponent`: if every coefficient at `F'`
  satisfies `a^n = 1`, then `Φ` carries the section at `diag(t^n)` to the
  section at `diag((e t)^n)`.
- `kpRootDiagonal_ringEquiv`: the root cocharacters `kpRootDiagonal i j`
  commute with `e`.

## The exceptional condition

Let now `F` and `F'` be nonarchimedean local fields, `e` a homeomorphism, the
coefficients the `n`-th roots of unity, and `P` and `P'` inducing data that
correspond under `Φ` (`KPPrincipalSeriesCharacter.Corresponds`).

- `Corresponds.kpRootPowerCharacter_eq`: the root power character of `P` at `x`
  equals that of `P'` at `e x`. Both are values of the inducing characters at
  sections on diagonal `n`-th powers, which `Φ` matches by the lemma above.
- `Corresponds.isKPExceptionalCharacter`: if the central character of `P'` is
  exceptional (`IsKPExceptionalCharacter`), so is that of `P`. The root power
  characters match and `|e x|_{F'} = |x|_F`
  (`LocalField.residueNormalizedAbsoluteValue_map`).

## Whittaker functionals

- `whittakerFunctionalsEquiv`: for a group isomorphism `Φ : G ≃* G'` that maps
  a subgroup `N` onto `N'` and carries the character `θ` to `θ'`, and a linear
  isomorphism `L : V ≃ₗ V'` with `L (ρ x v) = ρ' (Φ x) (L v)`, the map
  `ℓ' ↦ ℓ' ∘ L` is a linear isomorphism from the Whittaker functionals of `ρ'`
  for `(N', θ')` to those of `ρ` for `(N, θ)`.
- `UnitaryAdditiveCharacter.comapRingEquiv ψ' e he` is the additive character
  `ψ' ∘ e` of `F`. It is continuous because `e` is, and nontrivial because `e`
  is surjective.
- `kpWhittakerCharacter_ringEquiv`: on the lifted upper unipotent subgroups,
  which `Φ` matches (`map_mem_kpParabolicTriple_U_iff`), the standard generic
  character for `ψ'` at `Φ x` equals the standard generic character for
  `ψ' ∘ e` at `x`, since the first-superdiagonal sum commutes with `e`.
- `Corresponds.intertwinerRangeEquiv`: the range of the transported intertwiner
  `Corresponds.intertwinerTransport` and the range of `I'` are identified by the
  inverse of the principal series isomorphism of the target.
- `Corresponds.lift_rank_kpWhittakerFunctionals`: the Whittaker functionals on
  the two images of the intertwiners (`kpPrincipalSeriesIntertwinerImage`) have
  equal rank after lifting to a common universe. This follows from
  `whittakerFunctionalsEquiv` and `LinearEquiv.lift_rank_eq`.

## The conclusion at a cover

`kpExceptionalWhittakerExistenceAtCover_ringEquiv`: for covers of `GL_{r+1}`
over nonarchimedean local fields, with `e` a homeomorphism and `Φ`, `μ`, `H`,
`H'` as above,
`KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ` implies
`KPExceptionalWhittakerExistenceAtCover σ' H' c hn' hA' hσ'`.

Given the data at `F'`, the proof builds data at `F` as follows:

- the splitting data `D'.comap` along `Φ` and `GL_{r+1}(e)`, for which `Φ` is a
  homeomorphism;
- the faithful character `ε' ∘ μ`;
- the pulled-back inducing data `KPPrincipalSeriesCharacter.comap`, which is
  exceptional by `Corresponds.isKPExceptionalCharacter`;
- the lift `Φ⁻¹ g'` of the longest permutation;
- the Haar measure `intertwiningMeasureComap`;
- the intertwiner `Corresponds.intertwinerTransport`, which is given by the
  standard integral by `Corresponds.hasKPIntertwiningIntegral_intertwinerTransport`;
- the additive character `ψ' ∘ e`.

The hypothesis at `F` applied to these data, combined with
`Corresponds.lift_rank_kpWhittakerFunctionals`, gives the two rank statements
at `F'`: positivity and equality to `1` are preserved by `Cardinal.lift`.
