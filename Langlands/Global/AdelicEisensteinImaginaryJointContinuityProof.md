# Joint continuity of Eisenstein series on the imaginary axis

Module `Langlands.Global.AdelicEisensteinImaginaryJointContinuityProof`. Its single declaration,
`Langlands.Global.eisensteinImaginaryJointContinuity`, proves the Library statement
`Langlands.Global.EisensteinImaginaryJointContinuityStatement` (module
`Langlands.Global.AdelicWavePacketSiegelDecayReduction`) without hypotheses. The statement and
the theorem have no universe parameters. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Statement proved

Take a number field `F`, a connected reductive `G`, a parabolic `p : P → G` with geometric
unipotent radical `iU`, a rational Levi `l : M → P`, a presentation
`r : ParabolicRootPresentation p l a`, a maximal compact subgroup `K` with
`hK : IsIwasawaCompact p K`, a closed matrix embedding `rho`, and `φ ∈ A^2_P`
(`IsSquareIntegrableInducedForm`). Let `E : X^*(P) ⊗ ℂ → G(𝔸) → ℂ` and
`D ⊆ X^*(P) ⊗ ℂ` be such that

- `D` contains every imaginary parameter `imaginaryParameter F P x`, `x ∈ X^*(P) ⊗ ℝ`;
- for every `g`, `λ ↦ E λ g` is meromorphic in linear coordinates with domain of holomorphy `D`
  (`IsMeromorphicInCoordinatesOn`);
- for some `R`, `E λ = hK.eisensteinSeries φ λ` whenever `r.IsRegularParameter hA hT R λ`.

Then for every `n` and every real linear isomorphism `e : ℝⁿ ≃ₗ[ℝ] X^*(P) ⊗ ℝ`, the map
`(x, g) ↦ E (imaginaryParameter F P (e x)) g` is continuous on `ℝⁿ × G(𝔸)`.

The [statement page](AdelicWavePacketSiegelDecayReduction.md) explains the statement, its
notation and how it is derived from the sources.

## Source

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234, registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (1) and (6), p. 191,
  and the Corollary at the end of §8.6, p. 226.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`: Proposition 6 and its proof,
  printed pp. 329–330.

No source states joint continuity as such; the statement page derives it from these results.
In the statement, holomorphy of the continuation on the imaginary parameters (the content of
Lapid's Proposition 6) is a hypothesis, `D ⊇ i𝔞_P^*`, so the proof below does not use that
proposition. It does not use a Fréchet-valued power series either: it obtains joint continuity
from the root-hyperplane form of Bernstein–Lapid by Cauchy's integral formula.

## Proof

The proof is the term

```lean
eisensteinImaginaryJointContinuityReduction eisensteinJointRootHyperplane
```

which applies two Library theorems; it contains no other argument. Both names are in the
namespace `Langlands.Global`.

1. `eisensteinImaginaryJointContinuityReduction` (module
   `Langlands.Global.AdelicEisensteinImaginaryJointContinuityReduction`) proves
   `EisensteinImaginaryJointContinuityReductionStatement`, which is by definition the
   implication

   ```lean
   EisensteinJointRootHyperplaneStatement.{0} → EisensteinImaginaryJointContinuityStatement
   ```

   Its proof chooses complex coordinates `ℂ^m ≃ X^*(P) ⊗ ℂ`. At every point `s₀` of the
   domain `D`, the root-hyperplane form supplies a function `h(s, g)`, continuous on
   `W × G(𝔸)` for an open `W ∋ s₀`, that equals a power of a product of nonzero root forms in
   `s - s₀` times `E(s)(g)`. Cauchy's integral formula on a small circle in a direction
   transversal to all these root hyperplanes then writes `E(s)(g)`, for `s` near `s₀`, as an
   integral of `h` divided by the root product, which does not vanish on the circle. The
   integral is jointly continuous in `(s, g)` (`continuousAt_of_rootHyperplane_cleared`).
   Composing with the continuous real-linear map `x ↦ imaginaryParameter F P (e x)`, whose
   values lie in `D`, gives the statement.
2. `eisensteinJointRootHyperplane` (module
   `Langlands.Global.AdelicEisensteinJointRootHyperplaneProof`) proves
   `EisensteinJointRootHyperplaneStatement.{u}` at every universe level `u`, without
   hypotheses (Bernstein–Lapid, Theorem 2.3 (1), (6) and the Corollary of §8.6, number field
   case). Here it is used at level `0`, the level at which the reduction takes it.

The pages of these modules describe the proofs of their theorems and where they differ from the
sources. See the [statement](AdelicWavePacketSiegelDecayReduction.md),
[reduction](AdelicEisensteinImaginaryJointContinuityReduction.md) and
[root-hyperplane form](AdelicEisensteinJointRootHyperplaneProof.md).

## Scope

Only Eisenstein series induced from one parabolic, in the number field case, are covered. The
continuation `(E, D)` is arbitrary among those satisfying the hypotheses; the theorem does not
construct one and does not prove that `D` can be chosen to contain the imaginary parameters.
