# Uniform moderate growth of Eisenstein series on compact sets of unitary parameters

Module `Langlands.Global.AdelicEisensteinUnitaryGrowthProof`, namespace `Langlands.Global`.

`Langlands.Global.eisensteinUnitaryUniformGrowth` proves
`Langlands.Global.EisensteinUnitaryUniformGrowthStatement` with no hypotheses.
[Statement](AdelicEisensteinUnitaryGrowthStatement.md)

In the setting of that statement (a number field `F`, a connected reductive `G`, a parabolic
`p : P → G` with presentation `r`, a maximal compact `K` with `P(𝔸)K = G(𝔸)`
(`IsIwasawaCompact p K`), a closed matrix embedding `rho` of any size `N`, `N = 0` included,
and `φ ∈ A^2_P`), let `(E, D)` be a pointwise
continuation of the Eisenstein series `E(φ, ·)`: every `λ ↦ E λ g` is meromorphic in linear
coordinates with domain of holomorphy `D`, `D` contains `i𝔞_P^*`, and `E λ = E(φ, λ)` for
`λ` with sufficiently regular real part. Then for real linear coordinates
`e : ℝⁿ ≃ X^*(P) ⊗ ℝ` and a compact `C ⊆ ℝⁿ` there are an open subgroup `L ≤ G(𝔸_f)`, a real
`R` and a family `f` of smooth functions on `G(F) \ G(𝔸)` such that `f x` has underlying
function `E(i e(x))` for `x ∈ C` and `IsUniformGrowthFamily rho hsmooth hcalc L R f C`. That
is, all these functions are right invariant under `L`, and for every `u` in the complex
enveloping algebra there is one constant `M` with `|(u · f x)(g)| ≤ M ‖g‖^R` for all `x ∈ C`
and `g ∈ G(𝔸)`.

## Proof

The proof applies one Library theorem to another and adds no argument of its own.

1. `Langlands.Global.eisensteinMeromorphicContinuation` proves
   `EisensteinMeromorphicContinuationStatement.{u}` at every universe `u` (Bernstein–Lapid,
   Theorem 2.3 (1), in the Fréchet form of the Corollary at the end of §8.6). The proof uses
   it at universe `0`.
   [Meromorphic continuation](AdelicEisensteinContinuationProof.md)
2. `Langlands.Global.eisensteinUnitaryUniformGrowthReduction` proves
   `EisensteinUnitaryUniformGrowthReductionStatement`, the implication
   `EisensteinMeromorphicContinuationStatement.{0} → EisensteinUnitaryUniformGrowthStatement`.
   [Reduction](AdelicEisensteinUnitaryGrowthReduction.md)

The theorem is the reduction applied to the continuation at universe `0`. The number field of
`EisensteinUnitaryUniformGrowthStatement` lives in `Type`, and the reduction is stated with
the continuation at that universe.

The reduction's page describes how the conclusion follows. Near each point of the compact set
of imaginary parameters, the Fréchet-valued meromorphic continuation and the holomorphy of
every `λ ↦ E λ g` on `D` give a weakly holomorphic family in one space `𝔉^R_L`. Such a family
is locally bounded in every seminorm. A finite cover of the compact set then gives a common
level, exponent and bound. When `N = 0`, the group `G(𝔸)` is a single point and the bound is
proved directly with exponent `0`. Holomorphy of the continued series on `i𝔞_P^*` (Lapid 2011,
Proposition 6) is not used: the statement assumes holomorphy of every `λ ↦ E λ g` on `D`.

## Sources and provenance

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), 187–234, registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (1), p.191, and the
Corollary at the end of §8.6, p.226 (meromorphic continuation of `λ ↦ E(φ, λ)` in the Fréchet
spaces of functions of uniform moderate growth, with `R` and the level chosen locally in `λ`).

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`: Proposition 6, printed pp.329–330,
gives holomorphy of `E(φ, λ)` on `i𝔞_P^*` for `φ ∈ A^2_P`. The statement takes this as the
hypothesis `i𝔞_P^* ⊆ D`, so the proof does not use the proposition.

Provenance: derived. The statement is the consequence of Bernstein–Lapid's Corollary for
parameters in a compact subset of `i𝔞_P^*`, as explained in
[the statement's page](AdelicEisensteinUnitaryGrowthStatement.md). The proof is the
composition of the two theorems above. The implemented proofs of those theorems are described
on their own pages and may differ from the source in their routes.
