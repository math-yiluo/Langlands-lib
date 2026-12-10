# Similitudes of a positive definite rational form

The module `Langlands.AbelianVariety.PositiveFormSimilitude` holds the linear algebra behind
the last step of Weil's theorem in Mumford, *Abelian Varieties*, 2nd ed. (1974), §21,
printed pp. 203–206: an element `π` of a rational algebra with a positive involution `†` and
`π^† π = q` has all its complex conjugates of absolute value `q^{1/2}`. Mumford argues with
the semisimple algebra `ℚ[π]` and its decomposition into totally real and CM fields; the Lean
proof avoids that structure and works with one positive definite rational bilinear form. No
abelian varieties appear in this module.

Everything is in the namespace `Langlands.AbelianVariety.PositiveFormSimilitude`.

## Similitudes

- `sum_diag_mul_mul`: in a basis `v` orthogonal for `B`, the relation
  `B (T x) (T y) = q B(x, y)` reads `∑ₖ B(vₖ, vₖ) Mₖᵢ Mₖⱼ = q B(vᵢ, vⱼ)` for the matrix `M`
  of `T`.
- `normSq_eq_of_isSimilitude`: let `B` be a symmetric rational bilinear form on a
  finite-dimensional rational vector space with `B x x > 0` for `x ≠ 0`, and `T` a
  similitude of multiplier `q` (`B (T x) (T y) = q * B x y`). Every complex root `z` of
  `LinearMap.charpoly T` has `Complex.normSq z = q`.

  Proof: choose a `B`-orthogonal basis (`LinearMap.BilinForm.exists_orthogonal_basis`), with
  positive diagonal entries `dₖ = B(vₖ, vₖ)`. A root `z` of the characteristic polynomial
  is an eigenvalue of the complexified matrix `M`; take a complex eigenvector `w`. Then
  `∑ₖ dₖ |(Mw)ₖ|² = q ∑ₖ dₖ |wₖ|²` by `sum_diag_mul_mul`, and the left side is
  `|z|² ∑ₖ dₖ |wₖ|²`. The sum `∑ₖ dₖ |wₖ|²` is positive, so `|z|² = q`.

## Positive trace forms on an algebra

Let `E` be a rational algebra, `σ : E →ₗ[ℚ] E` and `t : E →ₗ[ℚ] F` with `F` a field
containing `ℚ`.

- `exists_bilinForm_of_trace`: if `t (σ a * a)` is (the image of) a rational number for
  every `a`, there is a rational bilinear form `B` on `E` with
  `B x y = t (σ x * y) + t (σ y * x)` in `F`. It is the polarization
  `s(x + y) - s(x) - s(y)` of the rational function `s(a) = t(σ a · a)`; bilinearity is
  checked after the injective map `ℚ → F`.
- `normSq_eq_of_involution_mul_self`: assume `σ (x * y) = σ y * σ x`, that `t (σ a * a)` is
  a positive rational for every `a ≠ 0`, that `π` is integral over `ℚ`, and that
  `σ π * π = q`. Then every complex root `z` of `minpoly ℚ π` has `Complex.normSq z = q`.

  Proof: restrict the form `B` of `exists_bilinForm_of_trace` to the finite-dimensional
  subalgebra `V = ℚ[π]` (`Algebra.adjoin ℚ {π}`). There it is symmetric and positive
  definite, as `B x x = 2 t (σ x · x)`. Left multiplication `T` by `π` on `V` is a
  similitude of multiplier `q`, since `σ(πx)(πy) = σx · (σπ π) · y = q σx · y`. Finally
  `minpoly ℚ π = minpoly ℚ T` (`minpoly.algHom_eq` through `Algebra.lmul` and the inclusion
  of `V`) divides `LinearMap.charpoly T`, and `normSq_eq_of_isSimilitude` applies.

  The form used is the symmetrization `t(x^† y) + t(y^† x)`, so the proof needs neither
  that `σ` is an involution nor that `t` is invariant under `σ`. It needs only that `σ`
  reverses products, which the Rosati involution does (`Langlands.AbelianScheme.Rosati.involution_mul`).

## The inverse of a similitude element

- `isUnit_and_eq_smul_inverse`: for any map `σ : E → E`, if `π` is integral over `ℚ` and
  `σ π * π = q` with `q ≠ 0`, then `π` is a unit and `σ π = q • Ring.inverse π`. This is the
  algebraic form of the relation `π^† = q π⁻¹`. Proof: `u = q⁻¹ σ π` is a left inverse of
  `π`. So multiplication by `π` is injective on the finite-dimensional algebra `ℚ[π]`, hence
  surjective, which gives a right inverse `w`. Then `u = w`.
