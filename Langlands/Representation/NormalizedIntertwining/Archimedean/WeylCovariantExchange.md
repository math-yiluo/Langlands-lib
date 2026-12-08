# Exchanging the forward and reverse radical integrals of a Levi-covariant function

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.WeylCovariantExchange`. Write
`w = w_σ`, `t = w_{σ⁻¹} w_σ`, `M` for the block Levi of `B`, `U'` for the target radical
`w⁻¹ U_{σB} w`, and, with the notation of `WeylRadicalMeasures`, `a(z)` for the common radical
point, `p(x) = forwardRadicalPoint B σ x = w⁻¹ n(x) w` for the forward radical point and
`p'(y) = reverseRadicalPoint B σ y = t⁻¹ n'(y) t` for the reverse radical point. Throughout,
`μ` is an additive Haar measure on `F` and the radical coordinates carry the products of `μ`
(`dx`, `dy`, `dz`); the Levi blocks carry the measures `borelHaar μT μ`, built from a
σ-finite Haar measure `μT` on `Fˣ`.

- `orderedBlockScale_mul`, `orderedBlockScale_pos`; Levi elements of `B` are read in `σB` through
  `WeylGeometry.permutedLevi`, the Levi element of `σB` conjugate to `m` by `w`.
- `targetScale B σ m` and `forwardScale B σ m`: the products of `orderedBlockScale` over all upper
  pairs of `σB` and over the inverted ones, multiplicative in `m`; by
  `lintegral_target_conj` and `lintegral_forward_conj` they are the factors by which conjugation
  by `ι_B(m)⁻¹` scales the target radical coordinates and the forward coordinates.
- `lintegral_pi_borelHaar_permuted`: block reindexing along `σ` preserves the products of the
  measures `borelHaar`.
- `exists_target_normalizer`: a continuous `ζ ≥ 0` with
  `∫_M χ(m) ∫ ζ(ι_B(m) u'(x) g) dx dm = 1` for every `g`, `χ = targetScale`, `u'(x)` the target
  radical point: `ParabolicNormalizer.exists_parabolic_normalizer` for `σB`, transported by `w`
  and rewritten from the order `u m` to `m u` with the scaling `χ`.
- `weylCutoff`: the extended nonnegative real function
  `φ(g) = ∫⁻_M χ(m) ∫⁻ ζ(ι_B(m) p(y) g) dy dm` (values in `[0, ∞]`). `weylCutoff_mul`:
  `φ(ι_B(m₀) g) = cV(m₀) χ(m₀⁻¹) φ(g)` with `cV = forwardScale`. `lintegral_weylCutoff`:
  `∫⁻ φ(a(z) g) dz = 1` for every `g`, since the target radical measure is the image of the
  forward and common coordinates (`targetRadicalMeasure_map_forward_mul_common`).
- `integral_exchange_weylCoordinates` (**main theorem**): let `μ` be an additive Haar measure
  on `F` that is invariant under negation, and let `dx`, `dy` be the products of `μ` over the
  forward and reverse coordinates. If `Ψ` is measurable,
  `Ψ(a(z) g) = Ψ(g)`, `Ψ(ι_B(m) g) = ρ(m) Ψ(g)` with `ρ · forwardScale = targetScale`, and
  `(k, x) ↦ Ψ(p(x) k)` is integrable for `compactHaar N` times the product measure, then
  `∫_K ∫ Ψ(p(x) k) dx dk = ∫_K ∫ Ψ(p'(y) k) dy dk`.

The proof follows the non-archimedean
`Langlands.Plancherel.CovariantIwasawaExchange.integral_exchange_covariant`, with the indicator
of the open compact subgroup replaced by the normalizing function `ζ`. The complex function
`Θ(g) = Ψ(g) · (φ(g)).toReal` is invariant under `M`. Since `∫⁻ φ(a(z) g) dz = 1`, the cutoff is
finite at `a(z) g` for almost every `z`, so on each common-radical fiber the real representative
`(φ(·)).toReal` integrates like `φ`. Through the common and forward coordinates and this
normalization, the forward
integral of `Ψ` is the integral of `Θ` over `K × U'`, written in the coordinates of `σB`; the
reverse integral is likewise the integral of `Θ` over `K × U_B`
(`sourceRadicalMeasure_map_common_mul_reverse`, `map_scalarRadicalPattern_eq_source`). The two
are equal by `LeviInvariantExchange.integral_exchange_leviInvariant`, which also gives the
integrability needed along the way.
