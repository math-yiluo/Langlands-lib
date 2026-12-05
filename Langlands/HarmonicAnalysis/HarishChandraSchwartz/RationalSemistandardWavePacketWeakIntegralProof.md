# The common-Levi constant term as a weak-term integral

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralProof`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

**Main theorem.** `commonLeviWeakIntegral :
CommonLeviWeakIntegralStatement C hindex Q hK hPK ρ hi`, for all the data of the statement
(module `RationalSemistandardWavePacketWeakIntegral`) in the independent field and
representation-carrier universes `u` and `uV`. The statement module is imported unchanged and
the theorem has exactly its type.

## What is proved

Under the hypotheses of `CommonLeviConstantTermStatement` (from `IsGenericCocharacter i ν` to
`ComponentSchwartzMembershipStatement`), let `τ` be a unit of `F` with `τⁿ → 0`, `t` a
component, `q` an index with `q.levi = t.1.levi`, `v` a section and `m` a point of the literal
Levi `M' = levi q`. Write `U' = radical q`, with the Haar measure `subgroupCompactOpenHaar`
giving `U' ∩ K` mass one. The weak integrand `e' = commonLeviWeakIntegrand C hindex Q τ t q v m`
is `e'(u) = ∫_O μ(ω) φ_{ω,u}^w_{P̄'}(m) dω`, where `φ_{ω,u}(g) = E^G_P v_ω(g u)` is the right
translate by `u` of the orbit coefficient `C.componentCoefficient t v ω`, `μ` is the component
density, and `^w_{P̄'}` is the weak constant term `oppositeWeakConstantTerm` along the opposite
`P̄' = P(χ⁻¹)` of the parabolic presented by `χ = C.presentation q`. Then `e'` is integrable on
`U'`, and the constant term `f^{(P')}(m)` of the wave packet `f = packet t v` along
`P' = P(χ)`, at the pair of identities (`constantTermInd` with `semistandardUnipotentModulus q`),
equals `∫_{U'} e'(u) du`. This is the identity that Waldspurger obtains in steps (1)–(5) of the
proof of Proposition VI.4.1(ii), with the convergence of `X^w` (printed pp. 306–310).

## Proof

The Lean proof is one application of `commonLeviWeakIntegralStatement_of_inputs` (module
`RationalSemistandardWavePacketWeakIntegralReduction`) to proofs of the four propositions of
`RationalSemistandardWavePacketWeakIntegralInputs`:

- `OppositeConstantTermThresholdStatement`, proved by `oppositeConstantTermThreshold` (module
  `RationalSemistandardWavePacketOppositeThresholdProof`): with `a = χ(τ)`, for every compact
  open `H` there is one threshold `N` such that for every section `Y` fixed by `H` in both
  factors, every orbit point `ω` and every `n ≥ N`, the orbit coefficient `f_ω = E^G_P Y_ω`
  satisfies `δ_{P̄'}(a⁻ⁿ)^{-1/2} f_ω(a⁻ⁿ) = (f_ω)_{P̄'}(a⁻ⁿ)`. Here `δ_{P̄'}^{1/2}` is the half
  modulus `Jacquet.dynamicHalfModulus` of the radical `Ū' = U(χ⁻¹)(F)` and `(f_ω)_{P̄'}` is the
  constant term along `P̄'` read along the powers of `a⁻¹ = χ⁻¹(τ)` (Waldspurger I.4.3 and I.5,
  as used on p. 307 after (2)).
- `OppositePositiveConstantTermDecayStatement`, proved by `oppositePositiveConstantTermDecay`
  (module `RationalSemistandardWavePacketPositiveConstantTermDecayProof`): the positive constant
  terms of the compressed sections `Tⁿ w` at `a⁻ⁿ`, `a = χ(τ)`, are at most
  `A δ_{P'}(a)^{n/2} rⁿ` with `0 ≤ r < 1` (Waldspurger's bound (4), p. 308).
- `OppositeWeakConstantTermIntegrabilityStatement`, proved by
  `oppositeWeakConstantTermIntegrability` (module
  `RationalSemistandardWavePacketWeakIntegrabilityProof`): the functions
  `ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` are integrable on the orbit (Lemma VI.2.1(ii), p. 296).
- `CommonLeviWeakIntegrabilityStatement`, proved by `commonLeviWeakIntegrability` (module
  `RationalSemistandardWavePacketWeakRadicalIntegrabilityProof`): the weak integrand `e'` is
  integrable on `U'` (VI.3 (5), p. 304, with Lemma II.4.3, p. 261).

The reduction supplies the rest of Waldspurger's argument. The integrability clause of the
statement is the fourth input. For the identity, write `a = χ(τ)` and `μ_U` for the Haar
measure of `U'`. The reduction chooses a compact open subgroup `H` of `G(F)` with an Iwahori
factorization `H = (H ∩ Ū')(H ∩ M')(H ∩ U')` contracted by `a`, such that `w = (1, m⁻¹) · v` is
fixed by `H` in both factors, and lets `T` be the compressed action of `a` on the `H`-fixed
sections of the first factor. It approximates `f^{(P')}(m)` by
`X_n = δ_{P'}(m)^{1/2} δ_{P'}(a)^{-n} μ_U(H ∩ U') f_{Tⁿw}(a⁻ⁿ)`, where `f_{Tⁿw}` is the packet
of `Tⁿw` (Waldspurger's steps (1)–(2), p. 307). With `U'_n = a⁻ⁿ (H ∩ U') aⁿ`, an increasing
sequence of compact open subgroups whose union is `U'`, it sets `W_n = ∫_{U'_n} e'(u) dμ_U(u)`,
and it splits `X_n = W_n + E_n`, where the error `E_n` is controlled by the threshold and the
positive-term decay (steps (3)–(5), pp. 307–309). Since `W_n → ∫_{U'} e'` and `E_n → 0`,
uniqueness of limits gives the identity.

## Source

[J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
proof of Proposition VI.4.1(ii), steps (1)–(5) and the convergence of `X^w`, printed pp. 306–310.
