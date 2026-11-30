# Meromorphic continuation of adelic Eisenstein series

Module `Langlands.Global.AdelicEisensteinContinuationProof`.

`Langlands.Global.eisensteinMeromorphicContinuation` proves
`Langlands.Global.EisensteinMeromorphicContinuationStatement.{u}` at an arbitrary universe
`u`, with no hypotheses. This is the meromorphic continuation of Eisenstein series of
Bernstein–Lapid, Theorem 2.3 (1), in the Fréchet form of the Corollary at the end of §8.6.
For an automorphic form `φ` on `U(𝔸) M(F) \ G(𝔸)` there is a function
`E' : X^*(P) ⊗ ℂ → (G(𝔸) → ℂ)` that equals `hK.eisensteinSeries φ λ` for `λ` with
sufficiently regular real part. In every linear coordinate system, near every point, it is
the underlying function of a meromorphic map into one of the Fréchet spaces
`UniformGrowthFrechetSpace`, and its values on the domain of that map are automorphic forms
on `G(F) \ G(𝔸)`.
[Statement](AdelicEisensteinContinuationStatement.md)

## Proof

The proof is the composition of four Library theorems. It adds no argument of its own.

1. `uniformGrowthLocalFiniteness` proves `UniformGrowthLocalFinitenessStatement`: the
   solutions of the system `Ξ_main` in the spaces `𝔉^R_L` are locally of finite type
   (Bernstein–Lapid, Theorem 7.2).
   [Local finiteness](AdelicLocalFinitenessProof.md)
2. `eisensteinSystemDomination` proves `EisensteinSystemDominationStatement`: the system
   characterizing the Eisenstein series is analytic, is dominated by `Ξ_main`, has
   automorphic solutions, and at regular parameters has the Eisenstein series as its only
   solution (Bernstein–Lapid, the Proposition of §8.4 with Lemma 8.1).
   [Domination](AdelicEisensteinSystemDominationProof.md)
3. `eisensteinAnalyticSystem_of_localFiniteness_of_domination` combines the two into
   `EisensteinAnalyticSystemStatement`: on every bounded open set of coordinates the
   characterizing system is an analytic system, locally of finite type in one space
   `𝔉^R_L`.
   [Analytic system](AdelicEisensteinAnalyticSystemReduction.md)
4. `eisensteinMeromorphicContinuation_of_analyticSystem` applies the holomorphic part of
   the principle of meromorphic continuation,
   `Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic` (Bernstein–Lapid,
   Theorem 3.3), to that system. It glues the local solution families by meromorphic
   uniqueness on charts that share an open set of regular parameters.
   [Continuation from the analytic system](AdelicEisensteinContinuationReduction.md),
   [continuation principle](../Analysis/Meromorphic/ContinuationPrincipleHolomorphicProof.md)

The universe levels of the continuation principle are those of the application: the
parameter space is in `Type`, the Fréchet space and the index type of the equations are in
`Type u`, and the equations take values in `ℂ`. Lean infers them.

## Provenance

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (1), p.191 (PDF
page 5); Theorem 3.3, p.194 (PDF page 8); Theorem 7.2, §7.2, pp.211–212, with its proof in
§7.6, pp.219–220; the Proposition of §8.4 and its proof, pp.223–224 (PDF pages 37–38); the
Corollary at the end of §8.6, p.226 (PDF page 40). The source deduces Theorem 2.3 (1) by applying Theorem 3.3 to the system of §8.4,
which Theorem 7.2 shows to be locally of finite type. The four steps above are that
deduction. The implemented proofs of the four theorems are described on their own pages
and may differ from the source in their routes.
