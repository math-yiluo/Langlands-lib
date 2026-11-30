# Proof of the reduction of the integrality of ℓ-adic slopes

`Langlands.Henniart.Laumon.slopeIntegralityReduction` proves
`SlopeIntegralityReductionStatement` (module
`Langlands.Correspondence.Laumon.SlopeIntegralityReductionStatement`). From
`SlopesExactStatement`, `FiniteInertiaPositiveBreakModelStatement` and
`Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement` it derives
`SlopeIntegralityStatement` (Laumon 1987, Théorème (2.1.2.6), p. 153). The universes are
those of the target.

## The key step

`exists_nat_mul_finrank_of_le_slopeSummand` states: for every real `μ` and every subspace `W`
of the slope summand `V_μ` stable under the elements of `H` mapped into inertia, `μ · dim W`
is a natural number. Besides the two finite-level inputs, it uses only the purity clause of
`SlopesExactStatement`: `V_μ ∩ V^{G^μ} = 0` for `μ > 0`.

- For `μ < 0`, `V_μ = 0`, so `W = 0`. For `μ = 0` the product is `0`.
- For `μ > 0`, `f` is injective and its range contains inertia `I`. This gives a continuous
  inverse `ψ : I →* H` of `f` on `I` (continuity from `Topology.IsEmbedding.continuous_iff`).
  Restricting along `ψ`, `W` becomes a representation of `I`
  (`stableSubspaceRepresentation`, `Langlands.Correspondence.LadicInvariantSubspace`).
  It is continuous and defined over a finite extension of `ℚ_ℓ`.
- Its fixed spaces under `G^u ∩ I`, `u > 0`, are `W ∩ A^{ψ(G^u ∩ I)}`
  (`finrank_fixedVectors_stableSubspaceRepresentation`):
  - for `u > μ` they are all of `W`: `G^u` lies in `G^{μ+}`, the closure of `⋃_{v>μ} G^v`,
    and `V_μ` is fixed by `G^{μ+}`;
  - for `0 < u ≤ μ` they are `0`: a vector of `W` fixed by `ψ(G^u ∩ I)` is fixed by every `h`
    with `f h ∈ G^μ`, because `G^μ ≤ G^u ≤ I`. It therefore lies in
    `V_μ ∩ V^{G^μ} = 0`.
- `FiniteInertiaPositiveBreakModelStatement` gives a continuous model `B` of `W` with finite
  image, the same rank and the same dimensions of positive upper fixed spaces.
- `exists_finiteInertia_complexModel` (`Langlands.Correspondence.Laumon.FiniteInertiaComplexModel`)
  applies to `B`, with the isomorphism `Langlands.GaloisRepresentation.padicAlgClComplexEquiv`.
  It gives a finite Galois `L/K` and a complex representation `ρ` of the inertia group of
  `L/K` of dimension `dim W`, whose upper fixed spaces are `0` for `0 < u ≤ μ` and everything
  for `u > μ`.
- By `inertiaSwanConductor_eq_of_single_break_finiteGalois`, the Swan conductor of `ρ` is
  `μ · dim W` (also when `W = 0`, where `ρ` has no break and both sides vanish). By `FiniteInertiaSwanIntegralityStatement`, applied to the finite extension
  `L` with `localTopologicalData K L`, this Swan conductor is a natural number.

## The three clauses

`slopeIntegralityReduction` applies `SlopesExactStatement` to `f`; wild inertia lies in `f`'s
range by `localWildInertia_le_absoluteInertia`
(`Langlands.Correspondence.Laumon.SlopeSummandTwist`). From it, the proof takes the finiteness of the
set of slopes, the stability of each `V_μ` under `H`, and the purity clause.

1. A slope `μ` has `d = dim V_μ > 0`. The key step for `W = V_μ` gives `μ · d = n` with
   `n ∈ ℕ`, so `μ = n / d` is rational.
2. The key step gives a natural number, hence an integer.
3. Write `μ · dim V_μ = N μ` with `N μ ∈ ℕ`. Then `N` vanishes off the finite set of slopes,
   and `s(V) = ∑ᶠ μ, N μ` (`AddMonoidHom.map_finsum` for `Nat.castAddMonoidHom`).

The module imports the statement module, `Langlands.Correspondence.LadicInvariantSubspace`,
`Langlands.Correspondence.Laumon.FiniteInertiaComplexModel`,
`Langlands.Correspondence.Laumon.SlopeSummandTwist` and
`Langlands.Galois.CoefficientIdentification`. `slopeIntegralityReduction` depends at most on
`propext`, `Classical.choice` and `Quot.sound`.
