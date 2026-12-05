# Matsushima's decomposition for the norm-one unitary group

Module `Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaSpectrumProof` (namespace
`Langlands.Shimura`) proves

`harrisUnitaryMatsushimaSpectrum n I d : HarrisUnitaryMatsushimaSpectrumStatement n I d`

for every `n`, `I`, `d`. The statement is in `HarrisUnitaryMatsushimaSpectrum`. Assume `1 < n`.
Let `Δ` be a discrete subgroup of `G¹ = HarrisUnitaryGroup n I d` with compact quotient
`Δ \ G¹`, and `π` a Lie action of `HarrisUnitaryLieAlgebra n I` on the smooth functions
`harrisUnitarySmoothQuotient n I d Δ` that differentiates right translation
(`IsHarrisUnitarySmoothQuotientDifferential`). Then there are a square-integrable realization
`L : HarrisUnitaryQuotientL2 n I d Δ` of the quotient and a family `S : J →
HarrisUnitaryMatsushimaSummand n I d Δ L π` of spectral summands with two properties:

- the summands `(S a).hilbert` form a Hilbert sum decomposition of `Lp ℂ 2 L.measure`. Each is a
  nonzero closed subspace that is invariant under right translation and topologically
  irreducible. Its compact-finite smooth part `(S a).space` is an irreducible, admissible,
  unitarizable `(𝔤, K)`-module;
- for every finite-dimensional module `W` with a representation `ρ` of `G¹` and a Lie action `ξ`
  that differentiates it (`IsHarrisUnitaryDifferential`), and every degree `i`, the relative
  cohomology `H^i(𝔤, K; C^∞(Δ \ G¹) ⊗ W)` is isomorphic to the algebraic direct sum over `a : J`
  of the relative cohomologies `H^i(𝔤, K; (S a).space ⊗ W)`.

The statement's Markdown page gives the precise formulation. The theorem uses only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Proof

The proof is a single term. It applies the reduction
`harrisUnitaryMatsushimaSpectrum_of_inputs` (module `HarrisUnitaryMatsushimaReduction`) to
proofs of its four inputs. These input statements are in `HarrisUnitaryMatsushimaInputs`:

- `HarrisUnitarySmoothProjectionStatement`: the orthogonal projection of `L²` onto a closed
  invariant subspace maps smooth classes to smooth classes. It is proved by
  `harrisUnitarySmoothProjection_preservesSmooth n I d` (module
  `HarrisUnitarySmoothProjection`).
- `HarrisUnitaryHarishChandraStatement`: the compact-finite constituent of an irreducible closed
  invariant subspace is an irreducible admissible `(𝔤, K)`-module. It is proved by
  `harrisUnitaryHarishChandra n I d` (module `HarrisUnitaryHarishChandraProof`).
- `HarrisUnitarySmoothCohomologyFiniteStatement`: the relative cohomology of the smooth
  functions with finite-dimensional coefficients is finite-dimensional. It is proved by
  `harrisUnitarySmoothCohomologyFinite n I d` (module `HarrisUnitarySmoothCohomologyFinite`).
- `HarrisUnitarySmoothSeparationStatement`: the separation of coboundaries, in the
  projected-cocycle form of the argument of Borel–Wallach, Lemma VII.3.3. Let `p j` be the
  smooth projections onto the summands of a Hilbert decomposition. If the relative cohomology
  `H^{q+1}(𝔤, K; C^∞(Δ \ G¹) ⊗ W)` is finite-dimensional, then a cocycle `c` of degree `q + 1`
  is a coboundary as soon as every projected cocycle `(p j ⊗ 1) ∘ c` is the differential of a
  cochain of degree `q`. In the reduction, this finiteness premise is supplied by the previous
  input. The statement is proved by
  `harrisUnitarySmoothSeparation_of_completeness (harrisUnitarySmoothCompleteness n I d)`.
  The reduction `harrisUnitarySmoothSeparation_of_completeness` (module
  `HarrisUnitarySmoothSeparationReduction`) derives it from
  `HarrisUnitarySmoothCompletenessStatement`: the smooth functions are complete for the square
  means of all their derivatives. That statement is proved by `harrisUnitarySmoothCompleteness`
  (module `HarrisUnitarySmoothCompletenessProof`).

The reduction module combines these inputs. The realization is `harrisUnitaryQuotientL2`, and
the summands are those of the Hilbert decomposition given by
`harrisUnitaryQuotientL2_discreteDecomposition`. `harrisUnitarySpectralSummand` makes each
summand a `HarrisUnitaryMatsushimaSummand`; the Harish-Chandra input supplies irreducibility
and admissibility of its compact-finite constituent, and the inner product of `L²` restricted to
the constituent makes it unitarizable. With the projection, finiteness and
separation inputs, `harrisUnitarySmoothCohomologyEquivDirectSum` identifies the cohomology of
`C^∞(Δ \ G¹) ⊗ W` with the direct sum of the cohomologies of the smooth parts of the summands.
Each of these is the cohomology of the compact-finite constituent
(`harrisUnitaryConstituentCohomologyEquiv`).

## Source

A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed., Mathematical Surveys and Monographs 67, American Mathematical
Society, 2000.

- The statement proved here is the form of Matsushima's decomposition in Chapter VII, §5, for a
  cocompact discrete subgroup `Γ` and a finite-dimensional `G`-module `E` (printed
  pp. 147–148). There, 5.1(1)–(2) decompose `L²(Γ \ G) = ⊕̂ m(π, Γ) H_π` and
  `C^∞(Γ \ G) = ⊕̂ m(π, Γ) H_π^∞`. Theorem 5.2(2) gives
  `H^*(Γ; E) = H^*(𝔤, K; (⊕̂ m(π, Γ) H_π^∞) ⊗ E)`; by 5.2, the topological sum may be replaced
  by the algebraic direct sum as in the proof of 3.2, and `H_π^∞` by its compact-finite vectors
  `H_{π,0}` (I.2.2). This yields
  `H^*(𝔤, K; C^∞(Γ \ G) ⊗ E) ≅ ⊕ m(π, Γ) H^*(𝔤, K; H_{π,0} ⊗ E)`. In the Lean statement each
  multiplicity appears as repetition of isomorphic summands in the Hilbert decomposition, and
  `W` plays the role of `E`.
- The argument replacing the topological sum by the algebraic one is the proof of
  Theorem VII.3.2 (printed pp. 143–144), with the finiteness 3.2(6) and Lemma VII.3.3
  (printed p. 144) on the closedness of coboundaries. There it is carried out for the
  `E`-twisted space `I₂(E)` of a unitary `Γ`-module `E` (VII.3.1); §5.2 states that the same
  argument applies.

The module pages of `HarrisUnitaryMatsushimaReduction` and of the input proofs listed above
describe how the Lean proofs follow or depart from these sources.
