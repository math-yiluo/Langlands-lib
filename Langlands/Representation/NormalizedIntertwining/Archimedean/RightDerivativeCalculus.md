# Iterated right derivatives of right translates

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.RightDerivativeCalculus`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`) and let `f : GL_N(F) → ℂ` be smooth. For a word
`D = [X₁, …, X_r]` of matrices in `M_N(F)` the Library's `iteratedRightDerivative F D f` is the
iterated right derivative `R(X₁) ⋯ R(X_r) f` (the right derivative `R(X) f(y)` differentiates `f`
at `y` in the direction `yX`), and `Whittaker.rightTranslation ℂ _ h f` is the right translate
`R(h) f = (z ↦ f(z h))`. The Library lemma `iteratedRightDerivative_rightTranslation` gives

`R(D) (R(h) f) (z) = R(h⁻¹ D h) f (z h)`,

where `h⁻¹ D h` is the word of conjugated letters `h⁻¹ X_j h`. This module expands the conjugated
letters in a fixed real basis of `M_N(F)` to show that `(h, k) ↦ R(D)(R(h) f)(k)` is jointly
continuous and to bound it polynomially in `‖h‖ ‖h⁻¹‖`. Taking the supremum over the compact
block Levi `K_M` (the set `compactLevi F B` of the module `LeviCurve`) yields a continuous
function of `h`, `leviSupMajorant`. These are elementary facts of calculus on `GL_N(F)`,
formulated here in the form needed to dominate derivatives of intertwining integrals.

Norms on `M_N(F)` are the operator norms of `open scoped Matrix.Norms.Operator` (the `ℓ^∞`
operator norm), as in the rest of the archimedean intertwining development.

## Main definitions

- `matrixBasis F N`: the real basis `Module.finBasis ℝ (M_N(F))` of `M_N(F)`, viewed as a real
  vector space.
- `adjointInv h X`: the conjugated direction `h⁻¹ X h` for `h ∈ GL_N(F)`.
- `leviSupMajorant F B D f h`: the supremum `sup_{k ∈ K_M} ‖R(D)(R(h) f)(k)‖` over the compact
  block Levi `K_M = compactLevi F B` of a block shape `B` (written with `sSup` of the image).

## Main statements

- `rightDerivative_eq_sum_basis`: `R(X) f = Σ_e c_e(X) R(b_e) f`, where `b_e` is the basis
  `matrixBasis F N` and `c_e(X)` the real coordinates of `X` in it.
- `iteratedRightDerivative_finset_sum`: `R(D)` is linear on finite complex linear combinations of
  smooth functions.
- `iteratedRightDerivative_append_singleton`: expanding the last letter,
  `R(D ++ [X]) f = Σ_e c_e(X) R(D) (R(b_e) f)`.
- `continuous_repr_adjointInv`: `h ↦ c_e(h⁻¹ X h)` is continuous on `GL_N(F)`.
- `continuous_iteratedRightDerivative_adjointInv`: `(z, h) ↦ R(h⁻¹ D h) f (z)` is jointly
  continuous.
- `continuous_iteratedRightDerivative_rightTranslation`: `(h, k) ↦ R(D)(R(h) f)(k)` is jointly
  continuous.
- `exists_bound_iteratedRightDerivative_adjointInv`: let `S` be a complex subspace of smooth
  functions on `GL_N(F)` that is closed under every right derivative `R(X)`, and let `w ≥ 0` be a
  weight such that every `f ∈ S` satisfies `‖f z‖ ≤ C_f w(z)` for some constant. Then for every
  word `D` and every `f ∈ S` there is `C ≥ 0` with

  `‖R(h⁻¹ D h) f (z)‖ ≤ C (‖h‖ ‖h⁻¹‖)^{|D|} w(z)` for all `h, z`,

  where `|D|` is the length of the word.
- `isCompact_compactLevi`, `one_mem_compactLevi`: `K_M` is compact and contains `1`.
- `continuous_leviSupMajorant`: `h ↦ leviSupMajorant F B D f h` is continuous for smooth `f`.
- `norm_le_leviSupMajorant`: `‖R(D)(R(h) f)(k)‖ ≤ leviSupMajorant F B D f h` for `k ∈ K_M`.
- `leviSupMajorant_le`: any bound valid at all `k ∈ K_M` bounds the supremum.
- `leviSupMajorant_nonneg`: the supremum is nonnegative for smooth `f`.

## Proofs

- `rightDerivative_eq_sum_basis` writes `X = Σ_e c_e(X) b_e` (`Basis.sum_repr`) and applies the
  Library's real-linearity of `R(X)` in `X` (`rightDerivative_sum_smul`).
- `iteratedRightDerivative_finset_sum` is induction over the finite set, using the Library's
  `iteratedRightDerivative_add` and `iteratedRightDerivative_smul`; smoothness of the partial sums
  comes from `contMDiff_finsetSum` applied to `f_i` composed with the real-linear map
  `x ↦ c_i x` of `ℂ`.
- `iteratedRightDerivative_append_singleton` rewrites `R(D ++ [X]) f = R(D)(R(X) f)` (Library
  `iteratedRightDerivative_append`) and combines the two previous lemmas, using that right
  derivatives of smooth functions are smooth (`contMDiff_rightDerivative`).
- `continuous_repr_adjointInv`: the coordinate functional is a linear map on a finite-dimensional
  space, hence continuous, and `h ↦ h⁻¹ X h` is continuous on the units.
- `continuous_iteratedRightDerivative_adjointInv` is induction on the word from the right
  (`List.reverseRecOn`), simultaneously for all smooth `f`: for `D ++ [X]` the last letter
  `h⁻¹ X h` is expanded by `iteratedRightDerivative_append_singleton`, giving the finite sum
  `Σ_e c_e(h⁻¹ X h) · R(h⁻¹ D h)(R(b_e) f)(z)`, each term of which is a product of a continuous
  coefficient and a function continuous by the induction hypothesis applied to the smooth
  function `R(b_e) f`.
- `continuous_iteratedRightDerivative_rightTranslation` rewrites with
  `iteratedRightDerivative_rightTranslation` to the composite of the previous function with the
  continuous map `(h, k) ↦ (k h, h)`.
- `exists_bound_iteratedRightDerivative_adjointInv` is the same induction on the word, for all
  `f ∈ S` at once. For the empty word the bound is the hypothesis on `S`. For `D ++ [X]` the
  induction hypothesis applied to `R(b_e) f ∈ S` gives constants `C_e`; the coefficients satisfy
  `|c_e(h⁻¹ X h)| ≤ ‖c_e‖ ‖h⁻¹ X h‖ ≤ ‖c_e‖ ‖X‖ ‖h‖ ‖h⁻¹‖` (operator norm of the coordinate
  functional and submultiplicativity), so the expansion is bounded with the constant
  `Σ_e ‖c_e‖ ‖X‖ C_e` and one more factor `‖h‖ ‖h⁻¹‖`.
- `isCompact_compactLevi`: `K_M` is the image of the compact product `∏_i K_{N_i}` (the Library
  proves each `unitaryCompact F n` compact, here through `isCompact_unitaryCompact_set`) under
  the continuous block embedding `B.leviEmbeddingContinuous F`.
- `continuous_leviSupMajorant` is Mathlib's `IsCompact.continuous_sSup` applied to the jointly
  continuous function `(h, k) ↦ ‖R(D)(R(h) f)(k)‖` and the compact set `K_M`;
  `norm_le_leviSupMajorant` is `le_csSup` with boundedness from compactness of the image;
  `leviSupMajorant_le` is `csSup_le` (the image is nonempty since `1 ∈ K_M`).
