# Common tori of a commutant and of the paired twisted fixed algebra

Let `x ∈ GL_n(F)` be semisimple over a nonarchimedean local field `F`. Let `E / F` be cyclic of
degree `l` with generator `σ`, and `δ ∈ GL_n(E)` with `a⁻¹ N(δ) a = x`.

## Main declarations

- `ordinaryFixedAlgebra_eq_centralizer`: with the trivial automorphism, the fixed algebra of
  the adjoint of `y` is the commutant of `y`.
- `exists_centralizer_matrixProduct` (**commutants of semisimple matrices over local fields**): the
  commutant of a semisimple matrix over `F` is isomorphic to a finite product of split matrix
  algebras `M_{dᵢ}(Kᵢ)`, `dᵢ ≠ 0`, over finite extensions `Kᵢ` of `F` in the universe of `F`, which
  are nonarchimedean local fields for their module topologies.
- `exists_eq_sum_matrixFactorScalar`: every central element of `∏ᵢ M_{dᵢ}(Kᵢ)` is a sum of scalars
  in the factors.
- `tensorMap_id_injective`: scalar extension along a field extension preserves injectivity of
  algebra maps.
- `cyclicNormFixedElement_mem_center`, `cyclicAssociatedCenterEquiv_norm`: the norm `N(δ)` lies in
  the centre of the twisted fixed algebra, and the identification of centres sends it to `x`.
- `exists_torus_norm_element` (**the common torus element**): for common subfields `Tᵢ` of the
  paired factors, one `κ ∈ ∏ᵢ Tᵢ` is carried to `x` in the commutant and to `N(δ)` in the twisted
  fixed algebra.
- `mem_range_commonSubfieldToMatrix` (**self-centralization of the common torus**): if
  `[Tᵢ : Kᵢ] = dᵢ` and the coordinates of `θ` generate the `Tᵢ`, every element of
  `∏ᵢ M_{dᵢ}(Kᵢ)` commuting with the image of `θ` lies in the image of `∏ᵢ Tᵢ`.
- `exists_conj_commonSubfield` (**conjugacy of the two embeddings**): if `F` has characteristic
  zero and `[Tᵢ : Kᵢ] = dᵢ`, then `[∏ᵢ Tᵢ : F] = n` and one `g ∈ GL_n(E)` conjugates the embedding
  of `∏ᵢ Tᵢ` into `M_n(E)` through the twisted fixed algebra to the embedding through the commutant
  of `x`. Characteristic zero makes `∏ᵢ Tᵢ` separable over `F`, which gives the generator `θ` used
  in the proof.
- `isRegularSemisimple_of_commute_mem_range` (**regularity in the common torus**): let `F` have
  characteristic zero. If `γ ∈ GL_n(F)` is the image of an element of `∏ᵢ Tᵢ` and every matrix
  commuting with `γ` lies in the image of `∏ᵢ Tᵢ`, then `γ` is regular semisimple. The
  characteristic-zero hypothesis is needed. Take `F = 𝔽_p((t))` and `T = F(α)` with `α^p = t`,
  and let `γ` be multiplication by `α` on `T` over `F`. Then `γ` is semisimple and its commutant
  is exactly the embedded `T`, but its characteristic polynomial `X^p - t` is inseparable, so `γ`
  is not regular semisimple.

## Proofs

- The decomposition of the commutant is the Library's `exists_split_matrix_factors` (module
  `SemisimpleMatrixCentralizer`), with the fields `Kᵢ` given the valuation and local field
  structure of finite extensions (`LocalField.FiniteExtension.valuativeRel`,
  `isLocalField_of_isModuleTopology`).
- The common torus element: `x` is central in its commutant, hence a sum of scalars `kᵢ ∈ Kᵢ`; the
  element `κ = (kᵢ)` of `∏ᵢ Tᵢ` maps to `x`, and since `N(δ)` is the central element of the twisted
  fixed algebra paired with `x`, it maps to `N(δ)` as well.
- Self-centralization: factorwise this is `mem_range_of_commute_generator` (module
  `TorusCommutant`) for the maximal subfield `Tᵢ` of `M_{dᵢ}(Kᵢ)`.
- Conjugacy: choose a generator `θ` of `∏ᵢ Tᵢ` over `F` (`exists_adjoin_pi_eq_top`). Both
  embeddings extend to injective `E`-algebra maps `E ⊗[F] ∏ᵢ Tᵢ → M_n(E)` (`tensorMap_id_injective`),
  and `exists_conj_of_adjoin_eq_top` (module `MonogenicEmbeddingConjugacy`) makes them conjugate.
- Regularity: the commutant of `γ` is contained in the commutative image of `∏ᵢ Tᵢ`, so it is
  commutative, and `isRegularSemisimple_of_centralizer_comm` (module
  `CommutativeCentralizerRegular`) applies.

## Origin

Standard structure theory of semisimple elements of `GL_n` and of their twisted centralizers in
cyclic base change (J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula* (1989), Chapter 1, §1).
