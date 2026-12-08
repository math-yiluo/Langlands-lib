# Holomorphy of Eisenstein series on the imaginary axis

Module `Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof`. Its declaration
`Langlands.Global.eisensteinImaginaryAxisHolomorphy` proves the Library statement
`Langlands.Global.EisensteinImaginaryAxisHolomorphyStatement` (module
`Langlands.Global.AdelicEisensteinImaginaryHolomorphyStatement`; Lapid 2011, Proposition 6)
without hypotheses. The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Statement proved

Take a number field `F`, a connected reductive `G`, a parabolic `p : P → G` with geometric
unipotent radical `iU`, a rational Levi `l : M → P` and a split component presented by
`r : ParabolicRootPresentation p l a`; a maximal compact `K` with
`hK : IsIwasawaCompact p K`, a closed matrix embedding `rho` and the smooth-structure data
`hsmooth`, `hcalc`; and `φ ∈ A^2_P` (`IsSquareIntegrableInducedForm`). Let
`E : X^*(P) ⊗ ℂ → (G(𝔸) → ℂ)` and `D` be such that `λ ↦ E λ g` is meromorphic in linear
coordinates with domain of holomorphy `D` for every `g` (`IsMeromorphicInCoordinatesOn`), and
such that, for some `R`, `E λ = hK.eisensteinSeries φ λ` whenever
`r.IsRegularParameter hA hT R λ`. Then there are `E'` and `D'` with

1. `Set.range (imaginaryParameter F P) ⊆ D'`, that is, `i𝔞_P^* ⊆ D'`;
2. `λ ↦ E' λ g` meromorphic with domain of holomorphy `D'`, for every `g`;
3. `E' λ = E λ` for every `λ ∈ D ∩ D'`.

The [statement page](AdelicEisensteinImaginaryHolomorphyStatement.md) explains the notation,
why one domain `D'` for all `g` matches Lapid's assertion, and the correspondence with the
source.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`: Proposition 6 and its proof in §8,
pp. 328–330, which uses Lemma 10 (p. 329) with its bound (19), and the description of the
singularities of Eisenstein series along root hyperplanes (J. Bernstein and E. Lapid, J. Amer.
Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`,
Theorem 2.3 (1), (6) and the Corollary of §8.6).

## Proof

The proof is a term that applies Library theorems; it contains no other argument. All names
are in the namespace `Langlands.Global`.

1. `ImaginaryAxis.eisensteinImaginaryAxisHolomorphy_of_premises` (module
   `Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction`) proves the target from
   `EisensteinJointRootHyperplaneStatement.{0}`, `BoundedWavePacketNormBoundStatement` and
   `IwasawaCompatibleMeasureExistenceStatement`. Its page describes the argument: local
   division of the root-hyperplane numerator by the root product, controlled in `L²` by the
   bound (19), followed by gluing of the local holomorphic extensions into one `(E', D')`, and
   compares it with Lapid's argument by contradiction.
2. `eisensteinJointRootHyperplane` (module
   `Langlands.Global.AdelicEisensteinJointRootHyperplaneProof`) proves
   `EisensteinJointRootHyperplaneStatement.{u}` for every universe `u`, here at `u = 0`.
3. `boundedWavePacketNormBound_of_local` (module `Langlands.Global.BoundedWavePacketReduction`)
   derives `BoundedWavePacketNormBoundStatement` (bound (19) for bounded measurable
   coefficients) from `LocalWavePacketNormBoundStatement` (bound (19) for smooth coefficients)
   and `InducedInnerProductSesquilinearStatement`.
4. `localWavePacketNormBound` (module
   `Langlands.Global.LocalWavePacketNormBoundProof`) proves `LocalWavePacketNormBoundStatement`.
5. `inducedInnerProductSesquilinear` (module
   `Langlands.Global.InducedInnerProductSesquilinearProof`) proves
   `InducedInnerProductSesquilinearStatement`.
6. `iwasawaCompatibleMeasureExistence` (module
   `Langlands.Global.AdelicIwasawaCompatibleMeasureProof`) proves
   `IwasawaCompatibleMeasureExistenceStatement`.

The application

```lean
ImaginaryAxis.eisensteinImaginaryAxisHolomorphy_of_premises eisensteinJointRootHyperplane
  (boundedWavePacketNormBound_of_local localWavePacketNormBound inducedInnerProductSesquilinear)
  iwasawaCompatibleMeasureExistence
```

proves `EisensteinImaginaryAxisHolomorphyStatement`.

## Scope

Only Proposition 6 is proved here. The statement concerns Eisenstein series induced from one
parabolic, in the number field case, and a single `φ ∈ A^2_P`.
