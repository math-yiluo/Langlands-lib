# The density transport of Lemme V.2.1 at a special-vertex compact (proof)

The theorem `Langlands.HarishChandraSchwartz.rationalSourceDensityTransport`
proves the proposition `RationalSourceDensityTransportStatement` (module
`RationalSourceAssociationTransport`) with its universes `u, uV`.

## The result

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered
as `waldspurger-2003-plancherel` (PDF page = printed page − 234). Lemme V.2.1,
printed pp. 292–293, states `μ(sω) = μ(ω)` for `s ∈ W^G`. Remarque VII.2.4,
printed p. 320, uses this equality.

The Library statement takes a special-vertex compact `K`, Levi quotient Haar
measures normalized by `K`, and compact pictures and packet data `Q` using
`K`. For every Weyl section comparison datum `C`, every
`n : C.Lift t q` and every orbit point `x` of `t`,
`GlobalForm.componentDensity` at `orbitPointComparison t C q n x` in the
target orbit `C.target t q n` equals the density at `x` in the source orbit.

## Proof

The proof is one application of
`rationalSourceDensityTransport_of_commonLevi` (module
`RationalSourceDensityTransportReduction`) to two Library theorems.

- `Langlands.Plancherel.conditionalDynamicCommonLeviScalarAdmissible`
  (module `DynamicCommonLeviScalarAdmissibleProof`) proves
  `ConditionalDynamicCommonLeviScalarAdmissibleStatement`, Waldspurger's IV.3 (1)
  (`j_P` does not depend on `P ∈ P(M)`, printed pp. 285–286) for inducing
  representations that are admissible and of finite length.
- `Langlands.Plancherel.StandardIntertwining.CommonLeviSplitting.specialCompactSplitsAlong`
  (module `SpecialCompactCommonLeviSplittingProof`) proves that a compact with
  Weyl representatives and the parabolic factorizations of a generic
  cocharacter splits along `P(ξ)` and `P(ξ')` whenever the pairings of `ξ` and
  `ξ'` vanish at the same relative roots (`SpecialCompactSplitsAlongStatement`).

The reduction expresses the density at an orbit representative as
`∏ γ(M_α|M)²` times the value of `j⁻¹` at the trivial character.
It transports the scalar by conjugation along the compact Weyl lift
(IV.3 (3)) and by changing the parabolic with the same Levi (IV.3 (1)).
The constant is invariant under conjugation in `K` and independent of the
choice of parabolic with the same Levi. [Reduction](RationalSourceDensityTransportReduction.md)
