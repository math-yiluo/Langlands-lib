# Lapid's limit of the integrated main terms (§8, p.328)

Module `Langlands.Global.LocalWavePacketMainTermLimitProof` proves
`Langlands.Global.WavePacketMainTermLimitStatement` (module
`Langlands.Global.LocalWavePacketMainTermLimitStatement`) as the theorem
`Langlands.Global.wavePacketMainTermLimit`, with no hypotheses.

The proposition is the limit of the integrated main terms of formula (2) in Lapid's §8. Take
standard parabolic subgroups `P = P_J` and `P' = P_{J'}`, wave packets of holomorphic families of
inducing vectors, finite expansions of the intertwining operators applied to these vectors in
square-integrable forms, linear coordinates `(u, z)` adapted to the central parameter and a
direction `v₀` positive on the simple roots. Then the integral (18) of the main terms over the
two spectral parameters, normalized by `(2π)^{m − n − n'}`, tends along `T = j • v₀`,
`j → ∞`, to the right side of formula (4),
`∫ ∑_{w ∈ Ω(P, P')} (M(w, λ)φ(λ), φ'(wλ))_{P'} dλ`. The Markdown page of the statement module
gives the exact data and normalizations.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`
(PDF page = printed page + 9), §8, p.328, following J. Arthur, *On a family of distributions
obtained from Eisenstein series II: Explicit formulas*, Amer. J. Math. 104 (1982), §§1–2,
registered as `arthur-1982-eisenstein-distributions-II`. Lapid groups the main terms into
`(G, M)`-families, applies his Lemma 8 (§7, pp.326–327) to the inner integral and identifies the
limit with the right side of (4) by adjointness and change of variable. The `(G, M)`-family
property uses the functional equations of the intertwining operators, their unitarity on the
imaginary axis and Arthur's rank-one formula (1.3) (Arthur 1982, p.1293). Lapid takes these
properties of `M(w, λ)` as known.

The Lean proof follows this route through
`wavePacketMainTermLimitIntertwiningReduction` (module
`Langlands.Global.LocalWavePacketMainTermLimitIntertwiningReduction`). That theorem proves
`WavePacketMainTermLimitStatement` from four statements on intertwining operators. The present
module supplies proofs of the four statements.

## The proof

The proof uses the continuation and cocycle theorems in the first two steps. The remaining
three theorems combine them with the regularity, isometry and expansion results below.

1. `intertwiningMeromorphicContinuation : IntertwiningMeromorphicContinuationStatement.{u}`
   (module `Langlands.Global.AdelicIntertwiningContinuationProof`): the meromorphic
   continuation of `M(w, λ)φ` as a finite sum `∑ i, coeff i λ * ψ i` with automorphic `ψ i` and
   coefficients meromorphic in linear coordinates (Bernstein–Lapid 2024, Theorem 2.3 (3)). It is
   `intertwiningMeromorphicContinuationReduction` applied to
   - `intertwiningFiniteSpan`, the finiteness Lemma of Bernstein–Lapid §8.2: the regular values
     of `M(w, λ)φ` lie in the span of finitely many automorphic forms;
   - `intertwiningWeakMeromorphicContinuation`, the continuation of Bernstein–Lapid §8.5 in the
     topology of pointwise convergence.
2. `intertwiningCocycle : IntertwiningCocycleStatement.{u}` (module
   `Langlands.Global.AdelicIntertwiningCocycleProof`): the cocycle relation
   `M(w'w, λ) = M(w', wλ) M(w, λ)` for the continued operators (Bernstein–Lapid 2024,
   Theorem 2.3 (5)). It is `intertwiningCocycle_of_inputs` applied to
   - `eisensteinFunctionalEquation`, the functional equation of Eisenstein series;
   - the theorem of step 1;
   - `eisensteinPointwiseContinuation`, the pointwise continuation of Eisenstein series for
     finite families;
   - `eisensteinGenericInjectivity`, the generic injectivity (8.4) of `φ ↦ E(φ, λ)` on finite
     families.
3. `intertwiningImaginaryUnitarity : IntertwiningImaginaryUnitarityStatement` (module
   `Langlands.Global.AdelicIntertwiningImaginaryUnitarityStatement`): a finite expansion of
   `M(w, λ)` on square-integrable forms `v j` admits coefficients that give the same functions,
   are meromorphic on one domain containing the imaginary axis, and at imaginary `λ` carry the
   inner products `(v j, v j')_P` to the inner products of the images
   (Mœglin–Waldspurger IV.3.12; Lapid 2011, p.312). It is
   `intertwiningImaginaryUnitarity_of_inputs` applied to three results.
   - `IntertwiningImaginaryIsometryStatement`, the isometry at imaginary points of holomorphy.
     It is `intertwiningImaginaryIsometry_of_inputs` applied to the continued adjunction
     `intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
     intertwiningReflectedRegionAgreement`, to the theorem of step 2 and to the theorem of
     step 1.
   - `inducedInnerProductGram`, the positive definiteness of the inner product on `A^2_P`.
   - `IntertwiningRootHyperplaneStatement.{0}`, the singularities of `M(w, λ)` along root
     hyperplanes. It is `intertwiningRootHyperplane_of_continuation` applied to
     `positiveChamberNonempty` and to `intertwiningRootFactorizationReduction` of the root
     factorization. That factorization is `intertwiningRootFactorization_of_inputs` applied to
     the theorems of steps 1 and 2, `intertwiningStandardization` and
     `intertwiningElementaryChain`.
4. `intertwiningSquareIntegrableExpansion : IntertwiningSquareIntegrableExpansionStatement`
   (module `Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement`): for
   `φ ∈ A^2_P`, a finite expansion `M(w, λ)φ = ∑ i, coeff i λ * ψ i` with `ψ i ∈ A^2_Q`, valid
   for `λ` sufficiently regular, whose coefficients are meromorphic on one domain containing the
   imaginary axis. This is the Library's form of Lapid's working hypothesis (Lapid 2011, §2,
   p.312). It is `intertwiningSquareIntegrableExpansionReduction` applied to
   - `intertwiningRegularSquareIntegrable_of_automorphy intertwiningUniformAutomorphy`: on a
     regular region, the intertwining integral carries `A^2_P` into `A^2_Q`;
   - the theorems of steps 1 and 3.
5. `wavePacketMainTermLimit : WavePacketMainTermLimitStatement` is
   `wavePacketMainTermLimitIntertwiningReduction` applied to the theorems of steps 4, 2 (at
   universe `0`) and 3 and to `standardIntertwiningWallShift` (module
   `Langlands.Global.AdelicStandardIntertwiningWallShiftProof`), which proves
   `StandardIntertwiningWallShiftStatement`: if `s ∈ Ω(S, S₂)` fixes pointwise the hyperplane
   `⟨μ, α^∨⟩ = 0` of `𝔞_S^*` for a simple root `α ∉ S`, then `M(s, μ + δ)φ = M(s, μ)φ`
   whenever `⟨δ, α^∨⟩ = 0`.

Steps 1 and 2 hold in every universe `u` of the number field. Steps 3 to 5 concern number fields
`F : Type`, as their statements do.

The Markdown pages of the modules named above give the data, the exact hypotheses and the sources
of each composed result.
