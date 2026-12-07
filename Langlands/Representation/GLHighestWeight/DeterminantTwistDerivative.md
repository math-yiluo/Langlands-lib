# Derivatives and brackets of the determinant-twisted highest weight model

The module `Langlands.Representation.GLHighestWeight.DeterminantTwist` defines the determinant-twisted polynomial model `hwTwist e c : (I → GL_n(S)) →* GL_{hwDim e}(S)` of a product of general linear groups over a commutative `ℚ`-algebra `S`. It also defines the matrix `hwTwistLie e c Z` of its differential. That module identifies the differential algebraically, through `hwTwist_one_add_smul`: at a square-zero perturbation `1 + ε Z` of the identity, the model takes the value `1 + ε hwTwistLie e c Z`. The present module proves that over `ℂ` this algebraic differential is the derivative of the model along curves in the classical sense. This is the elementary calculus fact that the derivative of a polynomial along a curve is obtained by substituting dual numbers. The module also shows that the differential respects commutators, so that over `ℂ` it is a homomorphism of Lie algebras. The proofs are written for this module.

## Polynomials along curves

Let `A` be a type of variables and `x : ℝ → A → ℂ` a family of curves whose coordinates `t ↦ x t a` have derivatives `x' a` at `t₀`. Write `inl z + inr w` for the dual number `z + w ε` (Mathlib's `DualNumber ℂ = TrivSqZeroExt ℂ ℂ`).

- `fst_aeval_dualNumber`: for a rational polynomial `p`, the first component of `p(x + x' ε)` is `p(x)`.
- `hasDerivAt_aeval_dualNumber`: the derivative of `t ↦ p(x t)` at `t₀` is the second component of `p(x t₀ + x' ε)`. The proof is an induction on `p`. Constants have derivative `0` and second component `0`. Sums are additive in both senses. For a product `q · X_a`, the product rule gives `q(x t₀) · x' a + q'(t₀) · x t₀ a`, which is the second component of `q(x t₀ + x' ε) · (x t₀ a + x' a ε)` by `DualNumber.snd_mul` and the previous statement.

## Determinants

- `det_eq_aeval_mvPolynomialX`: over any commutative `ℚ`-algebra, the determinant of a square matrix is the evaluation at its entries of the determinant of Mathlib's generic matrix `Matrix.mvPolynomialX`.
- `hasDerivAt_det_of_eq_one`: if `γ : ℝ → Matrix (Fin m) (Fin m) ℂ` satisfies `γ t₀ = 1` and its entries have derivatives `Z a b` at `t₀`, then `t ↦ det (γ t)` has derivative `trace Z` at `t₀`. By the previous section the derivative is the second component of `det (1 + ε Z)`. Mathlib's `Matrix.det_one_add_smul` gives `det (1 + ε Z) = 1 + trace Z · ε`, because `ε² = 0`.
- `hasDerivAt_prod_det_zpow`: for a finite family of such curves `γ t i` with velocities `Z i` and integers `c i`, the function `t ↦ ∏ i, det (γ t i) ^ c i` has derivative `∑ i, c i · trace (Z i)` at `t₀`. The proof uses the chain rule for `z ↦ z ^ c i` at `z = 1` and Mathlib's product rule for finite products.

## The determinant-twisted model

Let `e : I → Fin n → ℕ` and `c : I → ℤ` be as in `DeterminantTwist`, with `I` finite.

- `hwEval_apply_eq_aeval`: the `(j, l)` entry of the polynomial model `hwEval e g` is the evaluation of the polynomial `hwMatrix e j l` at the entries of `g`. This holds by definition.
- `hwLie_map`: the matrix `hwLie e Z` of the differential of the polynomial model commutes with ring homomorphisms applied to the entries.
- `hwTwist_val_apply`: the `(j, l)` entry of `hwTwist e c g`, for `g : I → GL_n(ℂ)`, is `(∏ i, det (g i) ^ c i) · (hwMatrix e j l)(g)`.
- `hasDerivAt_hwTwist`: let `γ : ℝ → (I → GL_n(ℂ))` satisfy `γ t₀ = 1`, and let the entries `t ↦ (γ t i) a b` have derivatives `Z i a b` at `t₀`. Then each entry `t ↦ (hwTwist e c (γ t)) j l` has derivative `(hwTwistLie e c Z) j l` at `t₀`. By the product rule and the two derivative computations above, the derivative is `(∑ i, c i · trace (Z i)) · 1_{jl} + s`. Here `s` is the second component of the `(j, l)` entry of `hwEval e (1 + ε Z)`. By `hwEval_one_add_smul` (over `DualNumber ℂ`) and `hwLie_map`, `s` is `(hwLie e Z) j l`. The sum is the `(j, l)` entry of `hwTwistLie e c Z = hwLie e Z + (∑ i, c i · trace (Z i)) • 1`.

## Brackets

The section variables are a commutative `ℚ`-algebra `S` and families `Z, W : I → Matrix (Fin n) (Fin n) S`; products of families are taken placewise.

- `hwLie_commutator`: `hwLie e (Z * W - W * Z) = hwLie e Z * hwLie e W - hwLie e W * hwLie e Z`. The Library's `der_commutator` states that `Z ↦ D_Z` takes commutators to commutators of derivations, and `der_basisPolyS` states that `D_Z` sends the basis polynomial `basisPolyS e S l` to `∑ j, hwLie e Z j l • basisPolyS e S j`. Applying both sides of `der_commutator` to `basisPolyS e S l` and collecting coefficients expresses both sides in the basis. The coordinates are then compared with `coord_sum`.
- `hwTwistLie_commutator`: the same identity for `hwTwistLie e c`. The determinant term of `hwTwistLie e c (Z * W - W * Z)` vanishes because `trace (Z i * W i) = trace (W i * Z i)`. The scalar terms `a • 1` and `b • 1` of `hwTwistLie e c Z` and `hwTwistLie e c W` cancel in the commutator.
- `hwTwistLieHom e c : (I → Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℂ` is `hwTwistLie e c` as a homomorphism of complex Lie algebras, where both sides carry the commutator bracket of their associative algebra structure (`hwTwistLieHom_apply`). Additivity and `ℂ`-linearity follow from the definitions of `hwLie` and `hwTwistLie` as sums, and the bracket is `hwTwistLie_commutator`.
