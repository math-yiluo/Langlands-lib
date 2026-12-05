# The analytic system characterizing Eisenstein series: proof

`Langlands.Global.eisensteinAnalyticSystem` proves
`Langlands.Global.EisensteinAnalyticSystemStatement.{u}` at an arbitrary universe `u`, with no
hypotheses. In the setting of `EisensteinMeromorphicContinuationStatement` it gives a regularity
threshold `R₀`. For every linear coordinate system `e : ℂⁿ ≃ X^*(P) ⊗ ℂ` and every bounded open
`W ⊆ ℂⁿ` it gives a growth exponent `R`, an open subgroup `L ≤ G(𝔸_f)` and a family of scalar
linear equations on `𝔉^R_L` parametrized by `W`. The system is analytic and locally of finite
type on `W`. At every `s ∈ W` with `e s` `R₀`-regular it has exactly one solution, the Eisenstein
series `E(φ, e s)`. At every `s ∈ W` all its solutions are automorphic forms.
[Statement](AdelicEisensteinAnalyticSystemStatement.md)

## Proof

The proof is the single term

```lean
eisensteinAnalyticSystemReduction uniformGrowthLocalFiniteness eisensteinSystemDomination
```

and applies three Library theorems:

1. `eisensteinAnalyticSystemReduction` (module
   `Langlands.Global.AdelicEisensteinAnalyticSystemReduction`) proves
   `EisensteinAnalyticSystemReductionStatement`, the implication
   `UniformGrowthLocalFinitenessStatement → EisensteinSystemDominationStatement →
   EisensteinAnalyticSystemStatement`.
   [Reduction](AdelicEisensteinAnalyticSystemReduction.md)
2. `uniformGrowthLocalFiniteness` (module `Langlands.Global.AdelicLocalFinitenessProof`) proves
   `UniformGrowthLocalFinitenessStatement`. This is Bernstein–Lapid, Theorem 7.2, in Fréchet
   form: for every compact open `L` and every parameter `s₀` there are an open neighbourhood `U`
   of `s₀` and an exponent `R₀` such that, for every `R ≥ R₀`, the solutions of the admissible
   system `Ξ_main` in `𝔉^R_L` are of finite type on `U`.
   [Local finiteness](AdelicLocalFinitenessProof.md)
3. `eisensteinSystemDomination` (module `Langlands.Global.AdelicEisensteinSystemDominationProof`)
   proves `EisensteinSystemDominationStatement`. This is Bernstein–Lapid, Proposition 8.4 with
   Lemma 8.1, with the domination of the characterizing system by `Ξ_main` made explicit. For
   every sufficiently large `R` at a fixed compact open level, the characterizing system on
   `𝔉^R_L` is analytic, every solution solves `Ξ_main`, every solution is automorphic, and at
   regular parameters the unique solution is the Eisenstein series.
   [Domination](AdelicEisensteinSystemDominationProof.md)

As in the last paragraph of the proof of the Proposition of §8.4, the reduction applies
Theorem 7.2 to the system of §7.2 implied by the characterizing equations. The closure of the
bounded set `W` is compact. Finitely
many of the neighbourhoods on which Theorem 7.2 gives finite type cover it. One exponent `R`
larger than all of the corresponding exponents and the domination threshold then works on all of
`W`. Domination puts every solution of the characterizing system at `s` into the solutions of
`Ξ_main` at `s`, so the holomorphic finite-type parametrization of the latter also covers the
former. The remaining three conclusions are those of the domination statement at this `R`.

The theorem uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math.
Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`: the
Proposition of §8.4, journal pp. 223–224 (PDF pp. 37–38); Lemma 8.1, journal pp. 221–222 (PDF
pp. 35–36); Theorem 7.2, journal p. 212 (PDF p. 26); and the Corollary at the end of §8.6, journal
p. 226 (PDF p. 40), whose Fréchet form fixes one space `𝔉^R` over each bounded parameter set.
