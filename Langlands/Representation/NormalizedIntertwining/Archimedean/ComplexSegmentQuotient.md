# The segment quotients `J(δ, a, a + k)` of `GL_N(ℂ)`

`complexSegmentQuotientExistence` proves `SegmentQuotientExistenceFor ℂ complexParameterSystem`
(module `GenericSegmentInputs`). Let `δ` be an irreducible admissible discrete series block of
`GL_d(ℂ)` with `d > 0`, and let `k ∈ ℕ` and `a ∈ ℝ`. Then some block `J` of `GL_{(k+1)d}(ℂ)`
satisfies `IsSegmentQuotient J δ k hd rfl a`.

The source is Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.2 and §I.5. Over `ℂ` a discrete series block is a unitary character `χ` of `ℂˣ`, so `d = 1`.
The Langlands quotient `J(δ, a, a + k)` of `χ|·|^{a+k} × ⋯ × χ|·|^{a}` is then the character
`g ↦ χ(det g) |det g|_ℂ^{a + k/2}` of `GL_{k+1}(ℂ)`. The proof realizes it as the
one-dimensional block spanned by this function. It builds the quotient map from the Library's
invariant pairing of complex standard modules (`complexStandardDuality`), so no integration is
done in this module. Here `|z|_ℂ = ‖z‖²`. Declarations are in
`Langlands.NormalizedIntertwining.Archimedean`.

## The block of a determinant character

Fix a continuous character `η : ℂˣ →ₜ* ℂˣ` and write `detCharacter η g = η(det g)` (module
`ComplexStandardDeterminantTwist`).

- `detCharacterRepresentation η` is the one-dimensional representation `g ↦ η(det g)` on `ℂ`.
  `exists_norm_detCharacter_le` shows that `η ∘ det` has moderate growth: the representation is
  jointly continuous, so `exists_norm_le_unitHeight_pow` bounds its operator norms.
- `rightTranslation_detCharacter`: the right translate of `η ∘ det` by `g` is `η(det g)` times
  `η ∘ det`. `rightDerivative_detCharacter`: its right derivative along `X` is its derivative at
  `1` times `η ∘ det` (`rightDerivative_mul_left_of_eq`).
- `detCharacter_mem_kFiniteVectors`: `η ∘ det` is `K`-finite for every subgroup `K`, since its
  translates lie in the line it spans.
- `characterBlock η` is the block whose space is the line `ℂ ∙ (η ∘ det)`. The block axioms
  follow from the three facts above and `contMDiff_detCharacter`.
- `characterVector η` is `η ∘ det` as a nonzero vector of `(characterBlock η).KFinite`. Every
  vector is a multiple of it (`exists_eq_smul_characterVector`). `gkRep_characterVector` and
  `gkLie_characterVector` give the actions of `k ∈ U(n)` and of `1 ⊗ X` on it as scalars.
- `characterBlock_isIrreducibleAdmissible`: the `(𝔤, K)`-module is one-dimensional, so it is
  irreducible, and admissible because it is finite-dimensional.

## Quotients of standard modules onto a character block

Fix `N`, a list `ds` of complex characters and `η`. Assume that for every `i < N` the `i`-th
character of `ds` is `z ↦ η(z) |z|_ℂ^{(N−1)/2 − i}`.

- `detCharacter_inv_mem_kFiniteFunctions`: `η⁻¹ ∘ det` lies in the `K`-finite standard module of
  `ds' = ds.map complexCharacterDataInv`. It is smooth and `K`-finite. Its transformation under
  `diag(a) u` is `∏ η(a_i)⁻¹` (`detCharacter_borel`). Factor by factor this equals the inverse
  `i`-th character of `ds` times `|a_i|_ℂ^{(N−1)/2 − i}`, which is the factor that
  `principalSeriesCharacter` requires for `ds'`. The inverse characters come from
  `complexPositionCharacter_map_inv_mul`.
- `exists_characterBlock_quotient`: some surjective intertwiner maps the `K`-finite standard
  module of `ds` onto `(characterBlock η).KFinite`. `complexStandardDuality` gives a pairing `Q`
  between the standard modules of `ds` and `ds'`. It is invariant under `U(N)`, satisfies
  `Q(Xf, h) + Q(f, Xh) = 0` for all `X` in the complexified Lie algebra
  (`ComplexLinkedLanglandsQuotientDuality.pairing_lie`), and is nondegenerate in its second
  argument. Let `φ = η⁻¹ ∘ det` in the standard module of `ds'`, and define
  `q(f) = Q(f, φ) · (η ∘ det)`.
  - `K`: `R(k)φ = η(det k)⁻¹ φ`. Invariance gives `Q(R(k) f, φ) = η(det k) Q(f, φ)`
    (`detCharacter_inv_mul`), which is the action of `k` on `η ∘ det`.
  - Lie algebra: for `1 ⊗ X`, `Xφ` is the derivative of `η⁻¹ ∘ det` at `1` times `φ`. That
    derivative is the negative of the derivative of `η ∘ det` (`rightDerivative_detCharacter_inv`).
    The pairing identity then gives `q(Xf) = X q(f)`. A general element `c ⊗ X` is `c • (1 ⊗ X)`,
    and sums are handled by `TensorProduct.inductionOn`.
  - Surjectivity: `φ ≠ 0`, so some `f₀` has `Q(f₀, φ) ≠ 0`. The multiples of `f₀` then reach
    every multiple of `η ∘ det`.

## The proof of `complexSegmentQuotientExistence`

The parameter `x₀` of `δ` satisfies `IsComplexLanglandsParameter δ [x₀]`, whose length condition
forces `d = 1`. Put `s_c = a + k − c` for `c = 0, …, k`, take `x_c = x₀` and
`ds = LeviTensor.complexTwistedList x s`. Its `c`-th character is
`characterOfParams x₀.weight (x₀.exponent + s_c)`.

1. `LeviTensor.exists_complexInducedEquiv` (module `LeviComplexStandard`) gives an intertwining
   linear equivalence `e` between the `K`-finite standard module of `ds` and the `K`-finite block
   induction `inducedKFinite (fun _ => δ) s`.
2. Let `η` be the character of `characterOfParams x₀.weight (x₀.exponent + (a + k/2))`. By
   `LeviTensor.character_complexTwist` the `i`-th character of `ds` is
   `z ↦ x₀(z) |z|_ℂ^{a+k−i}`, and `η(z) = x₀(z) |z|_ℂ^{a+k/2}`. Since
   `a + k − i = (a + k/2) + (k/2 − i)` and `N = k + 1`, the hypothesis of
   `exists_characterBlock_quotient` holds (`Complex.cpow_add`). That theorem gives a surjective
   intertwiner `q` onto `(characterBlock η).KFinite`.
3. `J = characterBlock η` is irreducible and admissible
   (`characterBlock_isIrreducibleAdmissible`). The required map is `q ∘ e⁻¹`, which is surjective
   and intertwining (`LeviTensor.symm_mem_coefficientIntertwiners`).
