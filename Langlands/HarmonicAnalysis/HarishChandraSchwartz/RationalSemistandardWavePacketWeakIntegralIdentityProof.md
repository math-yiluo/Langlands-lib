# The weak-term integral as the scaled Weyl sum: proof

`commonLeviWeakIntegralIdentity` proves `CommonLeviWeakIntegralIdentityStatement`, stated in
`RationalSemistandardWavePacketWeakIntegral`, for all data `C hindex Q hK hPK ρ hi` of that
statement and with no further hypotheses. It formalizes the evaluation of `X^w` in the proof of
Proposition VI.4.1(ii) of Waldspurger, *La formule de Plancherel pour les groupes p-adiques
d'après Harish-Chandra*, printed pp. 310–313: under the hypotheses of the statement, for every
unit `τ` with `τⁿ → 0`, every component `t`, every index `q` with `q.levi = t.1.levi` satisfying
the normalization condition, every compatible system `lift` of compact Weyl lifts, every
section `v` and every point `m` of `levi q`, if the weak-term integrand
`commonLeviWeakIntegrand C hindex Q τ t q v m` is integrable on the radical `U' = radical q`
for `subgroupCompactOpenHaar K hK (radical q) _`, then its integral over `U'` equals
`sourceWeylScale hG C.presentation hK t.1` (that is, `γ(G|M) c(G|M)²`) times the integral,
for the orbit measure `GlobalSynthesis.componentOrbitMeasure a ha mu hindex t`, of the Weyl
conjugacy sum of `constantTermWeylOrbit C (lift w) v ω 1 m`.

## Proof

The theorem is one term combining three results of the Library, all for the same data
`C hindex Q hK hPK ρ hi`.

- `commonLeviWeakIntegralIdentity_of_regularized` (module
  `RationalSemistandardWavePacketWeakIntegralIdentityReduction`) proves that
  `CommonLeviRegularizedWeakIntegrabilityStatement` and
  `CommonLeviRegularizedWeakLimitStatement` together imply
  `CommonLeviWeakIntegralIdentityStatement`. It regularizes the integrand by the power
  `h(u)^ε` of the opposite Iwasawa modulus, exchanges the integrals over `U'` and over the
  orbit for `ε > 0` (Fubini), and passes to the limit `ε → 0⁺` on both sides by dominated
  convergence (pp. 310–311 of the source).
- `commonLeviRegularizedWeakIntegrability` (module
  `RationalSemistandardWavePacketWeakRegularizationPolynomialProof`) proves
  `CommonLeviRegularizedWeakIntegrabilityStatement`: for every `ε > 0` the regularized
  integrand is integrable on `U' × O`.
- `commonLeviRegularizedWeakLimit` (module `RationalSemistandardWavePacketWeakLimitProof`)
  proves `CommonLeviRegularizedWeakLimitStatement`: for small `ε > 0` the regularized inner
  integrals are bounded almost everywhere on the orbit and tend almost everywhere, as
  `ε → 0⁺`, to the scaled Weyl sum (assertion (8) summed over `W(G|M)`, pp. 311–313).

`commonLeviWeakIntegralIdentity` applies the first to the other two.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
source ID `waldspurger-2003-plancherel`; the proof of Proposition VI.4.1(ii), printed
pp. 310–313.
