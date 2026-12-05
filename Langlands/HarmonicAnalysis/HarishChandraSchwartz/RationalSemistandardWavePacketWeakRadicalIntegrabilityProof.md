# Integrability of the common-Levi weak integrand on the radical

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRadicalIntegrabilityProof`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

The theorem `commonLeviWeakIntegrability` proves `CommonLeviWeakIntegrabilityStatement`
(module `RationalSemistandardWavePacketWeakIntegralInputs`) in the independent field and
representation-carrier universes `u` and `uV`. Under the hypotheses of
`CommonLeviConstantTermStatement`, for every unit `τ` with `τⁿ → 0`, every component `t`,
every index `q` with `q.levi = t.1.levi`, every section `v` and every `m` in the literal Levi
`M' = levi q`, the weak integrand `e' = commonLeviWeakIntegrand C hindex Q τ t q v m` is
integrable on the radical `U' = radical q`. The measure is `subgroupCompactOpenHaar`, the Haar
measure of `U'` giving `U' ∩ K` mass one. This is the convergence of `X^w` in Waldspurger's proof
of Proposition VI.4.1(ii), printed p. 310.

## Proof

The Lean proof is one application of `commonLeviWeakIntegrabilityStatement_of_inputs` (module
`RationalSemistandardWavePacketWeakIntegrabilityReduction`) to the two propositions of
`RationalSemistandardWavePacketWeakIntegrabilityInputs`:

- `CommonLeviWeakPacketDecayStatement`, proved by `commonLeviWeakPacketDecayStatement` (module
  `RationalSemistandardCommonLeviWeakPacketDecayProof`). For a fixed section and every real
  `r`, the orbit integral of the density times the weak constant term along `P̄' = P(χ⁻¹)` is
  bounded on `M'` by a constant times `Ξ^{M'}(x) (1 + σ(x))^{-r}`. This is the common-Levi case
  of Waldspurger's estimate VI.3 (5), p. 304.
- `OppositeIwasawaLeviWeightIntegrabilityStatement`, proved by
  `oppositeIwasawaLeviWeightIntegrability` (module
  `RationalSemistandardWavePacketOppositeIwasawaWeightProof`). For every presentation `χ` of
  `q` and every model of `M'` carrying the trace of `K`, whose spherical function is `Ξ^{M'}`,
  there is an exponent `e` such that, for each `m ∈ M'`, the weight `|δ_{P̄'}(z)^{1/2}| Ξ^{M'}(m z) (1 + σ(m z))^{-e}`, over
  all factorizations `u = z n k` of `u ∈ U'` with `z ∈ M'`, `n ∈ Ū'` and `k ∈ K`, has an
  integrable majorant on `U'`. This is Waldspurger's Lemma II.4.3, used with the comparison
  of Lemma II.3.4 (`oppositeIwasawa_modulusHeightComparison`).

The reduction writes `e'(u) = δ_{P̄'}(z)^{1/2} ∫_O μ(ω) (E^G_P ((k, 1) v)_ω)^w_{P̄'}(m z) dω`
for every factorization `u = z n k`. It bounds the packet integral by the decay estimate with
`r = e`, uniformly over the finitely many `K`-translates of `v`. The locally constant integrand
`e'` is then dominated by a constant multiple of the integrable majorant. In the source,
Waldspurger bounds `e(u')` by VI.3 (5) and integrates over `U'` by Lemma II.4.3.

[J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
proof of Proposition VI.4.1(ii), printed p. 310; VI.3 (5), p. 304; Lemmas II.3.4, p. 256, and
II.4.3, p. 261.
