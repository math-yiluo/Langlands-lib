# Cohomology of the Harris unitary group with a coefficient system split at the distinguished place

Module `Langlands.Shimura.Unitary.HarrisUnitaryCoefficientCohomology`. The general lemmas on
relative cohomology are in the namespace `Langlands.Archimedean.HarishChandraPair`, and the
results on the Harris unitary group in `Langlands.Shimura`. The module builds on
`HarrisUnitaryCoefficientFactor`, which builds on `HarrisUnitaryFactorTensorCohomology` and
`HarrisUnitaryFactorCohomology`.

Let `σ = harrisArchimedeanInvolution n I d`. Its unitary group `σ.unitary` is the real unitary
group of Harris's signature, and `HarrisUnitaryLieAlgebra n I = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` is the
complexification of its Lie algebra. The pair `harrisUnitaryPair n I d` has this Lie algebra
and the compact group `K₀,∞ = harrisUnitaryK n I d`. The pair `harrisUnitaryPair n Unit ()`
belongs to the factor at the distinguished index `d` alone, with compact group
`K₁ = harrisUnitaryK n Unit ()`.

For a module `(ρ, π)` of `harrisUnitaryPair n I d` on `V` and a coefficient system `(ξK, ξ)` on
`W`, the space `harrisUnitaryTensorCohomology ρ π ξK ξ q` (module
`HarrisUnitaryArchimedeanPair`) is the relative cohomology
`H^q(∏ 𝔤𝔩_n(ℂ), K₀,∞; V ⊗ W)`, with `ξK` restricted to `K₀,∞`. The module
`HarrisUnitaryCoefficientFactor` writes `W ≅ M ⊗ S`, where `M` is an irreducible representation
of the factors away from `d` and `S = Hom_{K'}(M, W)` is a coefficient system of the factor at
`d`. This module combines that splitting with `harrisFactorTensorCohomologyEquiv` and proves
\[
H^q\Big(\prod_{i\in I}\mathfrak{gl}_n(\mathbb C), K_{0,\infty}; V \otimes W\Big) \;\cong\;
H^q\big(\mathfrak{gl}_n(\mathbb C), K_1; (V \otimes M)_0 \otimes S\big),
\]
where `(V ⊗ M)₀` is the subspace of `V ⊗ M` on which the factors away from `d` act trivially.

Matrix sizes. The definitions and theorems of this module hold for every `n : ℕ`, as do those
of the three modules it builds on. For `n ≥ 1` the real group is `U(n - 1, 1) × ∏_{i ≠ d} U(n)`,
the factor at `d` is `U(n - 1, 1)` and `K₁ = harrisUnitaryK n Unit () = U(n - 1) × U(1)`. The
factor at `d` is noncompact for `n ≥ 2`. For `n = 1` it is `U(0, 1) ≅ U(1)`, which is compact.
At `n = 0` the matrix rings on `Fin 0` have one element, so all the groups are trivial and the
Lie algebras are zero (the convention of `HarrisUnitaryArchimedeanPair.md`). The names
`U(n - 1, 1)` and `U(n - 1) × U(1)` below refer to `n ≥ 1`. The factors away from `d` are the
groups `U(n)` for every `n`. Their product `K'` is compact, and it is trivial when `n = 0` or
`I = {d}`.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`. Proposition 4.11(ii),
  printed p. 129, uses cohomology with coefficients at all the real places. Lemme 3.9 and
  Corollaire 3.11, printed p. 118, treat one real place, a group `U(p, q)` and a coefficient
  system of it.

The isomorphism above reduces the cohomology of the product group to that of the factor at
`d`, the setting of Clozel's Lemme 3.9 and Corollaire 3.11, with the coefficient system `S` of
that factor and the module `(V ⊗ M)₀`. The statements are elementary and are not taken from
Clozel's paper. The proofs are self-contained, given the Library's relative cohomology
(`HarishChandraPair`, `RelativeLieCohomology`, `RelativeCohomologyMaps`) and the three modules
named above.

## General lemmas on relative cohomology

These hold for any `HarishChandraPair K L` over `ℂ`.

- `cohomologyEquivOfBijective P f hf q`: a bijective coefficient intertwiner `f` induces a
  linear isomorphism of `H^q` (`cohomologyEquivOfBijective_apply`: it is `cohomologyMap f q`).
  It is `cohomologyEquivOfValues` (module `HarrisUnitaryFactorCohomology`), whose hypothesis
  that every cochain value lies in the image of `f` holds because `f` is surjective.
- `coefficientIntertwinersLTensor f`: for a coefficient intertwiner `f : W → W'`, the map
  `1_V ⊗ f : V ⊗ W → V ⊗ W'` is a coefficient intertwiner for the tensor product actions
  (`Representation.tprod` and `lieTensorRepresentation`). The module
  `RelativeCohomologyTensorCoefficients` has the version `f ⊗ 1`
  (`tensorRightCoefficientIntertwiners`).
- `coefficientIntertwinersAssoc`: the associativity map `(V ⊗ W) ⊗ S → V ⊗ (W ⊗ S)`
  (`TensorProduct.assoc`) is a coefficient intertwiner for the tensor product actions.
- `tensor_hcov`: if two modules satisfy the compatibility `ρ(k) π(X) = π(Ad(k) X) ρ(k)` of a
  Harish-Chandra pair, so does their tensor product.

## The module `V ⊗ M`

Let `(ρ, π)` be a module of `harrisUnitaryPair n I d` on `V`, with the compatibility
`hρ : ρ(k) π(X) v = π(Ad(k) X) ρ(k) v`. Let `ξ` be the differential of `ξK`
(`IsHarrisUnitaryDifferential ξK ξ`), and let `M` be a subrepresentation of the restriction of
`ξK` to `K'` (`harrisFactorComplementRep ξK`).

- `harrisCoefficientPartK ρ M` is the representation `k ↦ ρ(k) ⊗ ρ_M(k)` of `K₀,∞` on
  `V ⊗ M`, where `ρ_M = harrisFactorPartK M` acts through `g ↦ incl(g_d)⁻¹ g ∈ K'`.
- `harrisCoefficientPartLie π M hξ` is `X ↦ π(X) ⊗ 1 + 1 ⊗ π_M(X)`, where
  `π_M = harrisFactorPartLie M hξ` acts by `ξ(X - incl(X_d))`.
- `harrisCoefficientPart_hcov`: `V ⊗ M` satisfies the compatibility of modules of
  `harrisUnitaryPair n I d` (`tensor_hcov` with `harrisFactorPart_hcov`).

The subspace `(V ⊗ M)₀` is `harrisFactorVectors` of this module (module
`HarrisUnitaryFactorCohomology`): the vectors fixed by every `k ∈ K₀,∞` with component `1` at
`d` and killed by every `X` with component `0` at `d`. The one-factor pair acts on it through
`harrisFactorVectorsUnitK` and `harrisFactorVectorsUnitLie`, that is, by `ρ ⊗ ρ_M` and
`π ⊗ 1 + 1 ⊗ π_M` on the image of the factor at `d`.

## The splitting map

- `harrisCoefficientSplitting M hξ` is the map
  `(V ⊗ M) ⊗ S → V ⊗ W`, `(v ⊗ m) ⊗ T ↦ v ⊗ T m` (`harrisCoefficientSplitting_tmul`), as a
  coefficient intertwiner of `harrisUnitaryPair n I d`. On the source, `K₀,∞` and
  `∏ 𝔤𝔩_n(ℂ)` act by `harrisFactorTensorK` and `harrisFactorTensorLie` (module
  `HarrisUnitaryFactorTensorCohomology`, with `A = V ⊗ M` and `B = S`), so the factor at `d`
  acts on `S` by `harrisFactorMultiplicityK M` and `harrisFactorMultiplicityLie M hξ`. On the
  target they act by `ρ ⊗ ξK` and `π ⊗ 1 + 1 ⊗ ξ`. The map is the composite of
  `coefficientIntertwinersAssoc` and `1_V ⊗ harrisFactorEvaluationIntertwiner M hξ`
  (`coefficientIntertwinersLTensor`).
- `harrisCoefficientSplitting_bijective`: if `W` is finite-dimensional, `ξ` is irreducible
  (`IsIrreducibleLieRepresentation ξ`) and `M` is an atom of the lattice of subrepresentations
  (an irreducible representation of `K'`), the map is bijective. The evaluation
  `M ⊗ S → W` is then a linear isomorphism (`harrisFactorEvaluationEquiv`), so `1_V` tensor it
  is one, and the associativity map is one.

## The cohomology equivalence

Assume `hρ`, that `W` is finite-dimensional, `hξ : IsHarrisUnitaryDifferential ξK ξ`,
`hirr : IsIrreducibleLieRepresentation ξ`, and `hM : IsAtom M`. Then
`harrisCoefficientCohomologyEquiv hρ hξ hirr M hM q` is a linear isomorphism between

- `(harrisUnitaryPair n Unit ()).tensorCohomology (harrisFactorVectorsUnitK n d _)
  (harrisFactorVectorsUnitLie n d _) ((harrisFactorMultiplicityK M).comp
  (harrisUnitaryK n Unit ()).subtype) (harrisFactorMultiplicityLie M hξ) q`, the relative
  cohomology of the one-factor pair with coefficients in `(V ⊗ M)₀ ⊗ S`, where the omitted
  argument is the compatibility `harrisCoefficientPart_hcov M hξ hρ`, and
- `harrisUnitaryTensorCohomology ρ π ξK ξ q`, the relative cohomology of the product pair with
  coefficients in `V ⊗ W`,

for every `n : ℕ` and every degree `q`. It is the composite of two isomorphisms.

1. `harrisFactorTensorCohomologyEquiv`, with `A = V ⊗ M` (compatibility
   `harrisCoefficientPart_hcov`) and `B = S` (compatibility `harrisFactorMultiplicity_hcov`),
   identifies `H^q` of the one-factor pair with coefficients in `(V ⊗ M)₀ ⊗ S` with `H^q` of
   the product pair with coefficients in `(V ⊗ M) ⊗ S`.
2. `cohomologyEquivOfBijective`, applied to `harrisCoefficientSplitting` and
   `harrisCoefficientSplitting_bijective`, identifies the latter with `H^q` of the product pair
   with coefficients in `V ⊗ W`.

No finiteness, admissibility or irreducibility is assumed of `V`.

`nontrivial_harrisUnitaryTensorCohomology_iff` states the consequence that
`harrisUnitaryTensorCohomology ρ π ξK ξ q` is nontrivial exactly when `H^q` of the one-factor
pair with coefficients in `(V ⊗ M)₀ ⊗ S` is.

Such an atom `M` exists when `W ≠ 0` is finite-dimensional (`harrisFactor_exists_isAtom` in
`HarrisUnitaryCoefficientFactor`). For a coefficient system as in
`HarrisSignatureCharts.IsClozelCoefficient` with highest weight `κ`, the module
`HarrisUnitaryCoefficientFactor` shows that `S` is finite-dimensional, that the action of
`𝔤𝔩_n(ℂ)` on it is irreducible with highest weight `κ_d`, and that this action is the
differential of the action of the factor at `d`.

## Scope

The module does not compute `(V ⊗ M)₀`. In particular it does not identify it with a space of
`K'`-intertwiners into `V`, and it does not relate it to the restriction of `V` to the factor at
`d`. It computes no cohomology of the one-factor pair, and it proves no Euler–Poincaré or
vanishing statement.
