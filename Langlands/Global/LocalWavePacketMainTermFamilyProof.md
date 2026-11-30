# Proof of the `(G, M)`-family relations of the main terms in Lapid's §8

Module `Langlands.Global.LocalWavePacketMainTermFamilyProof` proves
`Langlands.Global.wavePacketMainTermFamily : WavePacketMainTermFamilyStatement`
([statement](LocalWavePacketMainTermFamilyStatement.md)). The statement has two clauses about the
inner products `F^{e,β}_{S,t,t'}(λ, λ')` of the expansions of `M(t, λ)φ_j(λ)` and
`M(t', λ')φ'_{j'}(λ')` in `A^2_S` at imaginary parameters:

1. invariance under an element `s ∈ Ω(S, S₂)` that fixes the wall `⟨μ, α^∨⟩ = 0` pointwise,
   when `⟨tλ + t'λ̄', α^∨⟩ = 0`;
2. the value at `S = P`, `t₀ = 1`, `t' = w⁻¹`, `λ' = wλ`, which is the inner product
   `∑ coeff_w(λ) conj(b'(wλ)) (ψ_w, v')_{P'}` of the expansion of `M(w, λ)φ(λ)` with `φ'(wλ)`.

The proof introduces the binders of the statement and pairs two Library reductions:

- `wavePacketMainTermWallReduction` ([wall reduction](LocalWavePacketMainTermWallReduction.md))
  proves clause 1 from `IntertwiningSquareIntegrableExpansionStatement`,
  `IntertwiningCocycleStatement.{0}`, `IntertwiningImaginaryUnitarityStatement` and
  `StandardIntertwiningWallShiftStatement`;
- `wavePacketMainTermOriginReduction` ([origin reduction](LocalWavePacketMainTermOriginReduction.md))
  proves clause 2 from `IntertwiningSquareIntegrableExpansionStatement`.

After the binders are introduced, `WavePacketMainTermWallStatement` and
`WavePacketMainTermOriginStatement` are definitionally the two conjuncts of the target, so
`⟨wall, origin⟩` closes the goal.

## The four premises

Every premise is proved from Library theorems. The helper theorems are in the namespace
`Langlands.Global.MainTermFamily` and are stated in universe `0`, where the target lives.

- **Wall shift.** `standardIntertwiningWallShift`
  ([proof](AdelicStandardIntertwiningWallShiftProof.md)) proves
  `StandardIntertwiningWallShiftStatement`: `M(s, μ + δ)φ = M(s, μ)φ` when `⟨δ, α^∨⟩ = 0`.
- **Meromorphic continuation.** `MainTermFamily.intertwiningMeromorphicContinuation₀` applies
  `intertwiningMeromorphicContinuationReduction`
  ([reduction](AdelicIntertwiningContinuationReduction.md)) to `intertwiningFiniteSpan`
  ([proof](AdelicIntertwiningFiniteSpanProof.md)) and `intertwiningWeakMeromorphicContinuation`
  ([proof](AdelicIntertwiningWeakContinuationProof.md)).
- **Cocycle relation** `M(w'w, λ) = M(w', wλ) M(w, λ)`. `MainTermFamily.intertwiningCocycle₀`
  applies `intertwiningCocycle_of_inputs` ([reduction](AdelicIntertwiningCocycleReduction.md)) to
  `eisensteinFunctionalEquation` ([proof](AdelicEisensteinFunctionalEquationProof.md)), the
  continuation above, `eisensteinPointwiseContinuation`
  ([proof](AdelicEisensteinPointwiseContinuationProof.md)) and `eisensteinGenericInjectivity`
  ([proof](AdelicEisensteinGenericInjectivityProof.md)).
- **Unitarity on the imaginary axis.** `MainTermFamily.intertwiningImaginaryUnitarity` applies
  `intertwiningImaginaryUnitarity_of_inputs`
  ([reduction](AdelicIntertwiningImaginaryUnitarityReduction.md)) to three inputs:
  - the isometry identity `intertwiningImaginaryIsometry_of_inputs`
    ([reduction](AdelicIntertwiningImaginaryIsometryReduction.md)), fed with the continued
    adjunction `intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
    intertwiningReflectedRegionAgreement` ([reduction](AdelicIntertwiningAdjunctionReduction.md)),
    the cocycle relation and the continuation;
  - positivity of the inner product, `inducedInnerProductGram`
    ([proof](AdelicInducedInnerProductGramProof.md));
  - the root-hyperplane singularities. These come from `intertwiningRootHyperplane_of_continuation`
    ([reduction](AdelicRootHyperplaneReduction.md)) with `positiveChamberNonempty` and the
    root-factorization reduction `intertwiningRootFactorizationReduction`
    ([reduction](AdelicIntertwiningRootFactorizationReduction.md)). That reduction is applied to
    `intertwiningRootFactorization_of_inputs`
    ([assembly](AdelicIntertwiningRootFactorizationAssembly.md)) with the continuation, the cocycle
    relation, `intertwiningStandardization` and `intertwiningElementaryChain`.

  This is the argument of Mœglin–Waldspurger IV.3.12. Adjunction and the functional equation make
  `M(w, λ)` an isometry at imaginary points of holomorphy. A pole on the imaginary axis would force
  unbounded norms there, so there is none.
- **Per-vector expansions** of `M(w, λ)` on `A^2_P`. `MainTermFamily.intertwiningSquareIntegrableExpansion`
  applies `intertwiningSquareIntegrableExpansionReduction`
  ([reduction](AdelicIntertwiningSquareIntegrableExpansionReduction.md)) to
  `intertwiningRegularSquareIntegrable_of_automorphy intertwiningUniformAutomorphy`
  ([reduction](AdelicIntertwiningRegularSquareIntegrableReduction.md),
  [automorphy](AdelicIntertwiningAutomorphyProof.md)), the continuation and the unitarity above.

The proof adds no hypothesis to the target. The checked axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Sources

The mathematics is that of the two reductions and of the premises they use.

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9).
  §8, p.328: Lapid groups the main terms into `(G, M)`-families, and their value at `Λ = 0` is
  computed by adjointness (clause 2). §2, p.312: for imaginary `λ`, `M(w, λ)` is unitary, hence
  holomorphic (the unitarity premise).
- J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit
  formulas*, Amer. J. Math. 104 (1982), registered as `arthur-1982-eisenstein-distributions-II`,
  §1, pp.1292–1295 (functional equations (1.1)–(1.2), rank-one formula (1.3)) and §2,
  pp.1298–1299 (compatibility on common walls, clause 1).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, Theorem 2.3 (3)–(6), p.191, and
  §§8.2, 8.5–8.6, pp.222, 224–226. These give the finite-dimensional meromorphic continuation of
  the intertwining operators, their functional equations (including the generic injectivity
  (8.4) used for the cocycle relation) and the control of their singularities along root
  hyperplanes. They are the continuation, cocycle and root-hyperplane inputs above.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  registered as `moeglin-waldspurger-1995-spectral-decomposition`. II.1.8, pp.93–94, is the
  adjunction of intertwining operators. IV.3.12, p.161, proves holomorphy and unitarity on the
  imaginary axis, and VI.2.3, p.264, treats the discrete spectrum of `M`. Together with Lapid
  p.312, they are the source of the unitarity premise.
