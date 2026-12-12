# Unitary equivalence from an isomorphism of `(𝔤𝔩_n(ℂ), U(n))`-modules

Module: `Langlands.Representation.RealReductive.ComplexGroupUnitaryEquivalence`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

## Results

* `maximalCompact_eq`, `compactToUnitary`, `unitaryUnit_compactToUnitary`: the maximal
  compact subgroup of `complexMatrixGroup n` is the unitary group, viewed as unitary matrices.
* `finiteForm`: the inner product of `P` on its `U(n)`-finite vectors, as an invariant positive
  form (`InvariantPositiveForm`).
* `span_one_tmul`: the elements `1 ⊗ X` span `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)` over `ℂ`.
* `gkLie_skew`: `gkLie P (1 ⊗ X)` is skew for the inner product.
* `exists_isometry_of_gk`: an isomorphism `E` of `(𝔤𝔩_n(ℂ), U(n))`-modules between the
  `U(n)`-finite vectors of `P` and `Q` is a positive multiple `c^{1/2}` of an isometric
  isomorphism. This uses the Library's Schur lemma for invariant forms
  (`InvariantPairing.exists_pos_form_eq_of_intertwiner`), applied to the irreducible admissible
  module of `P`.
* `isAdmissible_harishChandra`: the Harish-Chandra module of `P` for `complexMatrixGroup n` is
  admissible.
* `exists_unitary_equiv_of_gk`: if the `U(n)`-finite vectors of `P` and `Q` are isomorphic as
  `(𝔤𝔩_n(ℂ), U(n))`-modules, then a unitary `U : P → Q` exists with `U P(g) = Q(g) U` for all
  `g`.

## Proof of `exists_unitary_equiv_of_gk`

Let `V` be the Harish-Chandra space of `P`, carrying the invariant form `b` of `P`.
1. `(P, id)` is a unitary globalization of `V` (`IsUnitaryGlobalization`).
2. The isometric isomorphism of `exists_isometry_of_gk`, composed with the comparison maps of
   `comparison` for `P` and `Q`, makes `Q` a unitary globalization of the same `V` with the same
   form `b`. The Lie algebra actions match: the Harish-Chandra modules of `P` and `Q` are
   identified through `P.lie` and `Q.lie` (`eP (1 ⊗ Y) = (Y, Ȳ)`).
3. The Library's uniqueness of unitary globalizations (`exists_unitary_intertwiner`) gives `U`.

## Provenance

* Uniqueness of the unitary globalization: N. Wallach, *Real Reductive Groups I* (1988),
  Theorem 3.4.11, printed pp. 85–86, as proved in the Library.
* Schur's lemma for invariant forms on irreducible admissible modules: the Library's
  `InvariantPairingRepresentability`.

The combination is derived.
