# Root-hyperplane form of Eisenstein series, jointly in the parameter and the group variable

Module `Langlands.Global.AdelicEisensteinJointRootHyperplaneProof`. Its single declaration,
`Langlands.Global.eisensteinJointRootHyperplane`, proves the Library statement
`Langlands.Global.EisensteinJointRootHyperplaneStatement.{u}` (module
`Langlands.Global.AdelicEisensteinJointRootHyperplaneStatement`) at an arbitrary universe level
`u`, without hypotheses. The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Statement proved

Take a number field `F`, a connected reductive `G`, a parabolic `p : P → G` with geometric
unipotent radical `iU`, a rational Levi `l : M → P`, a presentation
`r : ParabolicRootPresentation p l a`, a maximal compact `K` with `hK : IsIwasawaCompact p K`, a
closed matrix embedding `rho`, and an automorphic form `φ` on `U(𝔸) M(F) \ G(𝔸)`. Let
`EP : X^*(P) ⊗ ℂ → (G(𝔸) → ℂ)` and `DP` be such that `λ ↦ EP λ g` is meromorphic in linear
coordinates with domain of holomorphy `DP` for every `g` (`IsMeromorphicInCoordinatesOn`), and
such that, for some `R`, `EP λ = hK.eisensteinSeries φ λ` whenever
`r.IsRegularParameter hA hT R λ`. Then for every complex linear isomorphism
`e : ℂⁿ ≃ₗ[ℂ] X^*(P) ⊗ ℂ` and every `s₀ ∈ ℂⁿ` there are a finite set `S ⊆ r.unipotentRoots`, an
exponent `m`, an open set `W ∋ s₀` and one function `h : ℂⁿ → G(𝔸) → ℂ` such that

1. `r.realRootFunctional hA hT β ≠ 0` for every `β ∈ S`;
2. `(s, g) ↦ h s g` is continuous on `W × G(𝔸)`;
3. `s ↦ h s g` is complex differentiable on `W` for every `g`;
4. `h s (c * g) = h s g` for `s ∈ W`, `c ∈ rationalSubgroup F G` and every `g`;
5. `h s g = (∏ β ∈ S, r.rootFunctional hA hT β (e s - e s₀)) ^ m * EP (e s) g` for every `g`
   and every `s ∈ W` with `e s ∈ DP`.

The [statement page](AdelicEisensteinJointRootHyperplaneStatement.md) explains the statement,
its notation and its correspondence with the source.

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), 187–234, registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`. Page numbers are journal pages.

- Theorem 2.3 (1), p. 191: `E(φ, λ)` continues meromorphically to `𝔛_P` with values in
  automorphic forms of uniform moderate growth on `X = G(F) \ G(𝔸)`.
- Theorem 2.3 (6), p. 191: the singularities of `E(φ, λ)` lie along root hyperplanes.
- The Corollary at the end of §8.6, p. 226: near any `λ₀`, the product of `E(φ, λ)` with a
  power of `∏_{β ∈ Φ_P} ⟨λ - λ₀, β^∨⟩` has a convergent power series expansion in the Fréchet
  space `𝔉^R_smth(X)`.

The statement is the local, jointly continuous form of these results that the statement page
derives from them. The proof below obtains it from Library theorems; it does not use a
Fréchet-valued power series.

## Proof

The proof is a term that applies five Library theorems; it contains no other argument. All
names are in the namespace `Langlands.Global`.

1. `eisensteinJointRootHyperplaneReduction` (module
   `Langlands.Global.AdelicEisensteinJointRootHyperplaneReduction`) proves
   `EisensteinJointRootHyperplaneReductionStatement.{u}`, which is by definition the implication

   ```lean
   PositiveChamberNonemptyStatement.{u} → EisensteinMeromorphicContinuationStatement.{u} →
     EisensteinRootHyperplaneStatement.{u} → EisensteinJointRootHyperplaneStatement.{u}
   ```

   Its proof matches the uniform-growth-valued continuation with the scalar root-hyperplane
   form by scalar meromorphic uniqueness on a nonempty open region of regular parameters, and
   obtains joint continuity and left `G(F)`-invariance of the pole-cleared family from the
   cleared Fréchet-valued numerator. For a matrix embedding of size zero, the adelic point group is trivial.
2. `positiveChamberNonempty` (module `Langlands.Global.AdelicPositiveChamberProof`) proves
   `PositiveChamberNonemptyStatement.{u}`: for connected reductive `G` and every parabolic root
   presentation `r`, some parameter `λ` satisfies `r.IsRegularParameter hA hT 0 λ`.
3. `eisensteinMeromorphicContinuation` (module `Langlands.Global.AdelicEisensteinContinuationProof`)
   proves `EisensteinMeromorphicContinuationStatement.{u}`: the meromorphic continuation of
   Theorem 2.3 (1), as a locally meromorphic map into the Fréchet spaces
   `UniformGrowthFrechetSpace`, with automorphic values.
4. `eisensteinRootHyperplaneContinuation` (module
   `Langlands.Global.AdelicEisensteinRootHyperplaneContinuationProof`) proves
   `EisensteinRootHyperplaneContinuationStatement.{u}`: a pointwise meromorphic continuation
   on one common domain whose poles, in each linear coordinate system and near each point, are
   cleared by one root product for all adelic points (Theorem 2.3 (1), (6) and the Corollary of
   §8.6).
5. `eisensteinRootHyperplane_of_continuation` (module
   `Langlands.Global.AdelicRootHyperplaneReduction`) derives
   `EisensteinRootHyperplaneStatement.{u}` from `PositiveChamberNonemptyStatement.{u}` and
   `EisensteinRootHyperplaneContinuationStatement.{u}`: it transfers the root-hyperplane
   clearing of the continuation of step 4 to every admissible continuation `(EP, DP)`.

The application

```lean
eisensteinJointRootHyperplaneReduction positiveChamberNonempty
  eisensteinMeromorphicContinuation
  (eisensteinRootHyperplane_of_continuation positiveChamberNonempty
    eisensteinRootHyperplaneContinuation)
```

proves `EisensteinJointRootHyperplaneStatement.{u}`. The pages of the modules named above
describe the proofs of their theorems and where they differ from the source.

See the [statement](AdelicEisensteinJointRootHyperplaneStatement.md),
[reduction](AdelicEisensteinJointRootHyperplaneReduction.md),
[positive chamber](AdelicPositiveChamberProof.md),
[meromorphic continuation](AdelicEisensteinContinuationProof.md),
[root-hyperplane continuation](AdelicEisensteinRootHyperplaneContinuationProof.md) and
[scalar root-hyperplane reduction](AdelicRootHyperplaneReduction.md).

## Scope

Only Eisenstein series induced from one parabolic, in the number field case, are covered.
Holomorphy on the imaginary axis for square-integrable `φ` (Lapid 2011, Proposition 6) is a
separate statement, `EisensteinImaginaryAxisHolomorphyStatement`, which this module does not
prove.
