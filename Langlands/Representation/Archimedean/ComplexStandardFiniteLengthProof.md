# Proof of finite length of complex standard modules

Lean module: `Langlands.Representation.Archimedean.ComplexStandardFiniteLengthProof`
(namespace `Langlands.Archimedean`; auxiliary results in
`Langlands.Archimedean.ComplexStandardFiniteLength`).

## Statement proved

```lean
theorem complexStandardFiniteLength : ComplexStandardFiniteLengthStatement
```

`ComplexStandardFiniteLengthStatement` is the statement of the module
`Langlands.Representation.Archimedean.ComplexStandardFiniteLength`. Let `n : ℕ` and let
`ds : List ComplexCharacterData` have `ds.length = n`. Consider the lattice
`GKStableSubspaces (complexStandardRep n ds) (complexStandardLie n ds)`. Its elements are the
subspaces of the `U(n)`-finite functions of the complex standard module of `ds` that are stable
under right translation by `U(n)` and under the action of `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)`. The statement says
this lattice satisfies `WellFoundedLT` and `WellFoundedGT`. The list `ds` need not be in the
Langlands order. The proof adds no hypotheses.

The theorem is the case of `GL_n(ℂ)` of Harish-Chandra's finite-length theorem. The statement's
Markdown cites it as Knapp 1986, Corollary 10.42, and as used in Badulescu–Renard 2010,
Theorem 3.3 (i). The Lean proof does not follow a written proof line by line. It implements the
argument below. That argument combines the Langlands classification and central characters
with the finite-dimensionality of spaces of `U(n)`-intertwiners from finite-dimensional
`U(n)`-representations into the standard module.

## Auxiliary results in this module

* `eq_of_exponents`: character data are determined by `zExponent = exponent + weight / 2` and
  `zBarExponent = exponent - weight / 2`. The difference gives the weight and the sum gives the
  exponent. The character is then determined by the field `character_eq`.
* `exponentClass ds` is the set of lists `es` such that `es.map zExponent` is a permutation of
  `ds.map zExponent` and `es.map zBarExponent` is a permutation of `ds.map zBarExponent`.
  `exponentClass_finite` shows that this set is finite. The map
  `es ↦ (es.map zExponent, es.map zBarExponent)` is injective, by `eq_of_exponents` applied
  entrywise through `List.zip_map'` and `List.map_injective_iff`. Its image lies in the product
  of the two finite sets of permutations.
* `blockList ds k` is `ds.map zExponent` for `k = 0` and `ds.map zBarExponent` for `k = 1`.
  `shiftedWeight n l` is the weight `μ` with `μ i + ρ_i = l[i]`, where `ρ` is
  `Langlands.Automorphic.ComplexPlaceParameter.rho`. `ofFn_shiftedWeight` shows
  `List.ofFn (μ + ρ) = l` when `l.length = n`.
* `envelopingAction_center` restates the Library theorem
  `ComplexStandardCentralCharacter.envelopingAction_blockEnveloping` with this weight. The
  image `blockEnveloping n k z` of an element `z` of the centre of `U(𝔤𝔩_n(ℂ))` in block `k`
  acts on the complex standard module of `ds` by the scalar
  `VermaShifted.upperCharacter n (shiftedWeight n (blockList ds k)) z`.
* `mem_exponentClass_of_intertwine`. Assume every element of `U(𝔤)` that acts on the standard
  module of `ds` by a scalar acts on a module `Q` by the same scalar. Assume also that the
  standard module of `es` has a nonzero `𝔤`-intertwiner `A` into `Q`, with
  `ds.length = es.length = n`. Then `es ∈ exponentClass ds`. Pick `f` with `A f ≠ 0`. By
  `envelopingAction_intertwine`, `blockEnveloping n k z` multiplies `A f` both by the scalar for
  `es` and by the scalar for `ds`, so the two upper characters agree at every `z`. By
  `VermaShifted.upperCharacter_eq_iff` and `ofFn_shiftedWeight`, `blockList es k` is then a
  permutation of `blockList ds k` for `k = 0, 1`.
* `exists_orbitSpan_intertwiner`. For `es` of length `n` in the Langlands order
  (`IsComplexLanglandsOrdered`), the Library theorem `complexStandardLanglandsQuotient` gives
  the largest proper stable subspace `R` of the standard module of `es`. Choose `v ∉ R`. The
  orbit span `E` of `v` under `U(n)` is finite-dimensional, by the first clause of
  `isComplexGKModule_complexStandardModule`. In a basis of `E`,
  `GKModuleDensity.matrixRep` and `GKModuleDensity.inclusion` give the matrix representation
  `τ` of `U(n)` on `E` and the inclusion `j` of `E` into the standard module as an intertwiner
  (`GKModuleDensity.inclusion_mem`). The representation `τ` is finite-dimensional but need not
  be irreducible. The vector `v` is a value of `j`, so `j` does not take all its values in `R`.

## Proof of `complexStandardFiniteLength`

Fix `n`, `ds` with `ds.length = n`, and the lattice `S` of stable subspaces of the standard
module of `ds`.

1. *Finitely many test representations.* Let `S'` be the set of lists `es` in
   `exponentClass ds` with `es.length = n` and `IsComplexLanglandsOrdered es`. It is finite by
   `exponentClass_finite`. For each `i ∈ S'`, `exists_orbitSpan_intertwiner` gives the
   finite-dimensional `U(n)`-representation `τ i` (of dimension `d i`) on an orbit span in the
   standard module of `i`, its inclusion `j i`, and the largest proper stable subspace `R i` of
   that standard module, with `j i` not taking all its values in `R i`.
2. *Finite-dimensional intertwiner spaces.* For each `i`, the space
   `gkIntertwiners (complexStandardRep n ds) (d i) (τ i)` of `U(n)`-intertwiners from `τ i`
   into the standard module of `ds` is finite-dimensional. Evaluation at the identity is
   injective on it (`PrincipalSeries.gkIntertwinerValueAtOne_injective`) and lands in a
   finite-dimensional space. This holds whether or not `τ i` is irreducible.
3. *Detecting strict steps.* Let `W < N` in `S`. The module `ComplexGKSubquotient` provides
   `exists_irreducible_subquotient_lift`, which is applied to the standard module of `ds`. That
   module is a complex `(𝔤, K)`-module by `isComplexGKModule_complexStandardModule` and is
   admissible by `PrincipalSeries.isAdmissibleGKModule_principalSeriesRep`. The result is an
   irreducible admissible complex `(𝔤, K)`-module `Q` that inherits every scalar of `U(𝔤)` from
   the standard module of `ds` and whose nonzero `U(n)`-intertwiners lift into `N` without
   landing in `W`.
   * The Library theorem `complexLanglandsQuotient` (Langlands classification) gives a list
     `es` of length `n` in the Langlands order and a nonzero intertwining map `A` from the
     standard module of `es` to `Q`.
   * `mem_exponentClass_of_intertwine`, with `IsComplexStandardIntertwining.map_complexStandardLie`,
     gives `es ∈ exponentClass ds`. Hence `es` is an index `i ∈ S'`.
   * The Library theorem `eq_ker_of_largest_proper` gives `R i = ker A`, because `Q` is
     irreducible and `A ≠ 0`.
   * So `A ∘ₗ j i` is a nonzero `U(n)`-intertwiner from `τ i` into `Q`. The intertwining
     property uses `IsComplexStandardIntertwining.map_complexStandardRep`. By part (3) of
     `exists_irreducible_subquotient_lift`, it lifts to an intertwiner from `τ i` into the
     standard module of `ds` with all values in `N` and some value outside `W`.
4. *Conclusion.* `GKStableSubspaces.wellFounded_of_exists_intertwiner` (module
   `GKStableMultiplicity`) turns steps 1–3 into `WellFoundedLT S ∧ WellFoundedGT S`. It
   measures a stable subspace by the sum over `i` of the dimensions of the spaces of
   intertwiners from `τ i` with all values in that subspace.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
