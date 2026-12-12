# Proof of the reduction of Euler–Poincaré orbital integrals

Module: `Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionProof`, namespace
`Langlands.RealReductive`.

The reduction uses the Euler–Poincaré density as in Clozel–Labesse, *Orbital integrals
and distributions* (2011), Lemma 3.2, p. 111, and Proposition 3.3, p. 112.

## Declarations

- `RealReductiveGroup.isEllipticRegular_conj R hG hγ x`: when `⁰G = G`, `x⁻¹ γ x` is elliptic
  regular if `γ` is. Regularity is invariant under conjugation (`isRegular_conjugate_iff`), and
  the centralizer of `x⁻¹ γ x` is the image of that of `γ` under `y ↦ x⁻¹ y x`, compact as a
  continuous image of a compact set.
- `orbitalIntegralOn_zero m`: orbital integrals of the zero function vanish, for all orbital
  measure data `m`.
- `eulerPoincareOrbitalReduction R : EulerPoincareOrbitalReductionStatement R`, for every Borel
  measurable structure on `⊤ : Subgroup G`.

## Proof of `eulerPoincareOrbitalReduction`

Fix `F`, a Haar measure `μ` on `⁰G` and a neighbourhood `W` of `K`. Since `⁰G = ⊤` as
subgroups, `e = Subgroup.continuousMulEquivOfEq : ⁰G ≃ₜ* ⊤` is the identity on elements of
`G`; traces over `⊤` for `e_* μ` are traces over `⁰G` for `μ` (`HasTraceOn.of_map_equiv` in
`SubgroupTraceTransport`), and `e_* μ` is a Haar measure.

**No elliptic regular element.** Take `f = 0`. It is smooth, compactly supported with empty
support, and its `K × K`-translates span `0`. As `G` is connected, so is `K`
(`RealReductiveGroup.connectedSpace_maximalCompact`: the first factor of the inverse of the
Cartan decomposition `K × 𝔭 ≃ G`, `cartanDecomposition`, maps `G` continuously onto `K`). By
`NonEllipticFixedVectorStatement`, every `Ad(k)`, `k ∈ K`, therefore fixes a non-zero vector of
`𝔭`, so the Euler–Poincaré density `h` vanishes on
`K` (`eulerPoincareDensity_eq_zero_of_fixed`). By the Euler–Poincaré principle `h dk` has trace
`ep(𝔤, K; π ⊗ F)` on `K`; as a trace over `K` only involves the values on `K`
(`HasTraceOn.congr_subgroup`), the zero function has that trace too, and uniqueness of traces
(`HasTraceOn.unique`, with `hasTraceOn_zero`) gives `ep(𝔤, K; π ⊗ F) = 0`. So `0` has the
required traces over `⁰G`; its orbital integrals vanish (`orbitalIntegralOn_zero`), and the
elliptic condition is vacuous.

**Some elliptic regular element.** `G` is of inner type (`connectedRealPointsInnerType`, as
`R.IsConnectedRealPoints`). `EulerPoincareFunctionReductionStatement`, for the Haar measure
`e_* μ`, gives `f` with the regularity, support and finiteness properties and traces
`ep(𝔤, K; π ⊗ F)` over `⊤`, hence over `⁰G` for `μ`. Apply `RegularizedMeasureOrbitalStatement`
to `f` and `φ = h`: `h` is continuous and `K`-finite on `K`
(`isKFiniteDensity_eulerPoincareDensity`) and invariant under conjugation by `K`
(`eulerPoincareDensity_conj`), and `f` and `h dk` have the same traces, namely
`ep(𝔤, K; π ⊗ F)` by the Euler–Poincaré principle. This gives the vanishing of the regular
non-elliptic orbital integrals, and for elliptic regular `k ∈ K`

`m · det(1 − Ad(k) ∘ ι ∘ P | 𝔤) · O_k(f) = h(k)`,

with `P` the projection onto `𝔭` along `𝔨` and `ι` the inclusion of `𝔭`.

Now let `γ ∈ ⁰G` be elliptic regular, with orbital measure data `m` and centralizer mass `m₀`.
Its centralizer in `⁰G` is compact and contains `γ`, so `CompactSubgroupConjugateStatement`
gives `x` with `k = x⁻¹ γ x ∈ K`; `k` is elliptic regular (`isEllipticRegular_conj`). Transport
`m` by conjugation: the image measures of the centralizer Haar measure under
`twistedCentralizerConj` and of the quotient measure under `twistedQuotientConj` form orbital
measure data `m'` at `k` (`isCompatible_twistedQuotientConj`), with the same centralizer mass
and the same orbital integrals (`twistedOrbitalIntegral_twistedQuotientConj`). By
`eulerPoincareDensity_eq_trace_mul_det_lieAlgebra`, `h(k) = tr F(k) · det(1 − Ad(k) ∘ ι ∘ P)`,
and `tr F(k) = tr F(γ)` since characters of finite-dimensional representations are class
functions (`trace_action_conj`). So

`m₀ · d · O_γ(f) = tr F(γ) · d`, with `d = det(1 − Ad(k) ∘ ι ∘ P)`.

`Ad(k)` fixes no non-zero vector of `𝔭` (`eq_zero_of_maximalCompactAdjoint_eq_self`), so
`d ≠ 0` (`det_one_sub_adjoint_comp_projection_ne_zero`); cancelling `d` gives
`m₀ · O_γ(f) = tr F(γ)`.
