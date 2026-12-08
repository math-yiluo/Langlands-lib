# The limit of the regularized inner integrals: proof

`commonLeviRegularizedWeakLimit` proves `CommonLeviRegularizedWeakLimitStatement`, stated in
`RationalSemistandardWavePacketWeakRegularization`, with no hypotheses beyond those of that
statement. It formalizes assertion (8) in the proof of Proposition VI.4.1(ii) of Waldspurger,
*La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*, summed over
`W(G|M)`, together with its proof (9)–(10), printed pp. 311–313: there are `ε₀ > 0` and `B`
such that, for every `ε ∈ ]0, ε₀[`, the inner integral
`Y(ω, ε) = commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω` satisfies
`‖Y(ω, ε)‖ ≤ B` at almost every point `ω` of the orbit, and `Y(ω, ε)` tends, as `ε → 0⁺`, at
almost every `ω`, to `sourceWeylScale hG C.presentation hK t.1` (that is, `γ(G|M) c(G|M)²`)
times the Weyl conjugacy sum of `constantTermWeylOrbit C (lift w) v ω 1 m`.

## Proof

The theorem is one term combining two results of the Library.

- `commonLeviRegularizedWeakLimitReduction` (module
  `RationalSemistandardWavePacketWeakLimitReduction`) proves the implication
  `CommonLeviRegularizedWeakLocalFactorizationStatement → CommonLeviRegularizedWeakLimitStatement`
  for the same data `C hindex Q hK hPK ρ hi`. It passes from a factorization
  `Y = Σ_k ζ_k y_k` near each point `(ω₀, 0)`, with `y_k` continuous up to `ε = 0` and `ζ_k`
  bounded and tending to `1` almost everywhere, to the global bound and limit, using the
  compactness of the orbit (p. 313 of the source).
- `commonLeviRegularizedWeakLocalFactorization` (module
  `RationalSemistandardWavePacketWeakLocalFactorizationProof`) proves
  `CommonLeviRegularizedWeakLocalFactorizationStatement` for the same data, from the
  expansion of the inner integral over Weyl classes, the local pole data and the right limit
  of the density-weighted Weyl sum (pp. 311–313 of the source).

`commonLeviRegularizedWeakLimit` applies the first to the second.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
source ID `waldspurger-2003-plancherel`; the proof of Proposition VI.4.1(ii), printed
pp. 310–313.
