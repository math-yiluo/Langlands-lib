# Harish-Chandra's theorem for the summands of `L²(Δ \ G¹)`

Module `Langlands.Shimura.Unitary.HarrisUnitaryHarishChandraProof` (namespace
`Langlands.Shimura`) proves

`harrisUnitaryHarishChandra n I d : HarrisUnitaryHarishChandraStatement n I d`

for every `n`, `I`, `d`. The statement is in `HarrisUnitaryMatsushimaInputs`. Assume `1 < n`,
let `Δ` be a discrete subgroup of `G¹ = HarrisUnitaryGroup n I d` with compact quotient, `π` a
Lie action of `HarrisUnitaryLieAlgebra n I` on `harrisUnitarySmoothQuotient n I d Δ`
differentiating right translation (`IsHarrisUnitarySmoothQuotientDifferential`),
`L : HarrisUnitaryQuotientL2 n I d Δ` a square-integrable realization and `H` a nonzero closed
invariant subspace of `Lp ℂ 2 L.measure` whose only closed invariant subspaces are `0` and `H`.
Then `harrisUnitaryConstituent L H`, with the restricted compact and Lie actions, is an
irreducible (`IsIrreducibleGKModule`) and admissible (`IsAdmissibleGKModule`) `(𝔤, K)`-module.
The theorem uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof

The proof is one line:
`harrisUnitaryHarishChandra_of_dense n I d (harrisUnitaryConstituentDense n I d)`.

- `harrisUnitaryHarishChandra_of_dense` (module `HarrisUnitaryConstituentIrreducible`) derives
  the statement from the density statement `HarrisUnitaryConstituentDenseStatement n I d`.
  Irreducibility is `isIrreducibleGKModule_harrisUnitaryConstituent_of_dense` in that module.
  Write `ι = L.smoothEmbedding` and `V = harrisUnitaryConstituent L H`. The constituent is
  nonzero because, by density, `V = 0` would force `H = 0`. Let `M ≤ V` be a subspace stable
  under `K` and the Lie action, and `W` the closure of `ι(M)`. Density is used to prove that `W`
  is invariant under right translation by `K` and by the exponentials of the real Lie algebra,
  hence under `G¹` (`HarrisUnitaryGeneration`). Since `W ≤ H` is closed and invariant,
  topological irreducibility of `H` gives `W = 0` or `W = H`. If `W = 0`, then `ι m = 0` for
  every `m ∈ M`, and `M = 0` because `ι` is injective. If `W = H`, then for `v ∈ V` the class
  `ι v` lies in `W`, so the orthogonal projection onto `W` fixes it. By the closure recovery
  `starProjection_closure_map_mem` (module `HarrisUnitaryConstituentClosure`), the projection of
  `ι v` lies in `ι(M)`. So `ι v = ι m` for some `m ∈ M`, and injectivity of `ι` gives
  `v = m ∈ M`; hence `M = V`. Admissibility is
  `isAdmissibleGKModule_harrisUnitaryConstituent` (module `HarrisUnitaryConstituentAdmissible`):
  the Casimir operator acts by a scalar, and the elliptic regularity of the square-sum operator
  on the compact quotient makes the intertwiner spaces finite-dimensional.
- `harrisUnitaryConstituentDense` (module `HarrisUnitaryConstituentDensityProof`) proves the
  density statement: smooth classes are dense in `H`, and they are approximated by their
  compact averages against weights with finite-dimensional left-translation span
  (`HarrisUnitaryCompactAverage`).

## Source

N. Wallach, *Real reductive groups I*, Pure and Applied Mathematics 132, Academic Press, 1988:
Lemma 1.6.5 (printed p. 34): every `Ad(G)`-invariant element of the complex enveloping algebra
acts by a scalar on the smooth vectors of an irreducible unitary representation of `G`. When
`G` is connected these are the elements of the centre, but not in general. Here it is applied to
the Casimir element, which is invariant under `Ad(G¹)`; the Lean scalarity proof
(`HarrisUnitarySmoothCasimir`) likewise uses equivariance under the whole group `G¹`. Also
Theorem 3.4.10 (printed p. 85;
admissibility) and Theorem 3.4.11 (printed pp. 85–86; `H_K` is an irreducible
`(𝔤, K)`-module), together with §3.3.5 (printed p. 81; `H_K` is dense in `H`). The Lean proof
replaces Wallach's analyticity argument (Theorem 3.4.9) for irreducibility by bounded orthogonal
projections and the density of `H_K`. It obtains admissibility from elliptic regularity on the
compact quotient. The module pages of `HarrisUnitaryConstituentAdmissible`,
`HarrisUnitaryConstituentIrreducible` and `HarrisUnitaryConstituentDensityProof` describe the
routes in detail.
