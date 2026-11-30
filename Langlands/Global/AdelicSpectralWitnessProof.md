# A nonzero automorphic witness in the orthogonal complement

`Langlands.Global.spectralWitness` proves `Langlands.Global.SpectralWitnessStatement`
on the full rational quotient `[G] = G(F) \ G(𝔸)`, with the measure `μG` induced by
adelic Haar measure and counting measure on `G(F)`. Here `G` is an affine connected
reductive group scheme locally of finite type over a number field `F`. The statement
retains the closed matrix representation `rho`, the smoothness and differential
commutator data, and the maximal compact subgroup `K` in Iwasawa position with a
minimal parabolic.

Let `σ = rationalLogHeight F G rho`. The statement takes an arbitrary family `W` of
functions on `G(𝔸)` for which `y ↦ Θ(y.out) σ(y)^m` lies in `L²([G], μG)` for each
`Θ ∈ W` and each `m ∈ ℕ`, and whose `L²` orthogonal complement is stable under right
translation by `G(𝔸)`. A function `f ∈ L²([G], μG)` in this complement that is nonzero
as an `L²` class gives a pointwise nonzero witness, meaning `Φ(g) ≠ 0` for some `g`.
[Target statement](AdelicWavePacketCompletenessReduction.md#spectralwitnessstatement-delorme-lemma-710-bernstein-1988)

## Proof

The Lean term applies `spectralWitness_of_reduction` to `cyclicSpectralEigenfunction`
and `weightedSquareIntegrableModerateGrowth`. The first theorem gives an exponent `m`
and a pointwise nonzero `Φ` that is left `G(F)`-invariant, adelically smooth,
`K_∞`-finite and `𝔷`-finite. It also gives the unitary `A_G`-character of `Φ` and the
bound `y ↦ Φ(y.out) / σ(y)^m ∈ L²([G], μG)`. The second theorem gives moderate growth
from the smoothness, invariance, finiteness and weighted `L²` conditions. The
reduction combines these conclusions into `IsLogSquareIntegrableAutomorphicForm`.
[Cyclic spectral proof](AdelicCyclicSpectralEigenfunctionProof.md) ·
[Moderate growth proof](WeightedSquareIntegrableModerateGrowthProof.md)

For each `Θ ∈ W`, the family hypothesis puts `y ↦ Θ(y.out) σ(y)^m` in `L²([G], μG)`
at the exponent just obtained. Right-translation stability makes
every right translate of `f` orthogonal to `Θ`. The cyclic theorem's dual pairing
condition then gives `∫ y, Φ(y.out) conj(Θ(y.out)) ∂μG = 0`.
[Reduction proof](AdelicSpectralWitnessReduction.md#the-reduction-theorem)

## Provenance

Delorme's Lemma 7.10 obtains the witness from a distribution vector on an irreducible
constituent of the invariant orthogonal complement of the wave packet image. The
preliminary remark supplies the weighted `L²` origin of the witness condition. In
the Library, the cyclic proof works with the closed span of the right translates of
`f` and obtains an irreducible component using an extreme point of a compact convex
set of positive kernels. The weighted growth proof uses a reproducing kernel and
rational point counting in the positive matrix rank case.
[Cyclic distribution vector proof](AdelicCyclicDistributionVectorProof.md#provenance) ·
[Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)

The source locator is Lemma 7.10 and the preliminary remark after Theorem 7.9,
pp. 33–35 of the published PDF registered as `delorme-2023-spectral-theorem-langlands`,
SHA-256 `9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
