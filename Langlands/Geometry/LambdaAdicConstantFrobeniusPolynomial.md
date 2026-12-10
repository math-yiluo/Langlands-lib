# An integer polynomial with Weil-number roots killing Frobenius on `Hⁱ(Ȳ, ℚ̄_ℓ)`

The module `Langlands.Geometry.LambdaAdicConstantFrobeniusPolynomial` shows
that, for `Y` smooth and proper over a finite field `k₀` and `ℓ ≠ char k₀`,
the `j`-th power of the geometric Galois Frobenius on weil-conjectures'
pro-étale cohomology `Hⁱ(Ȳ, ℚ̄_ℓ)` of the geometric fibre `Ȳ` is killed by
an integer polynomial all of whose complex roots are Weil numbers of weight
`i` for `|k₀|ʲ`. The proof assumes purity of lisse Weil sheaves on smooth
proper schemes (`SmoothLisseWeilSheafPurityStatement` of
`Langlands.Geometry.EtaleSmoothProperPurityInputs`), which enters as a
hypothesis `hg`. The module is internal and asserts no result from the
literature. It is a step towards the purity of the cohomology with constant
coefficients of a smooth proper scheme over a finite field (Deligne,
*La conjecture de Weil. II*, Corollaire 3.3.9). The integer polynomial is
what allows the statement to be passed to finite levels `Hⁱ(Ȳ, ℤ/ℓᵐ)` and
from there to other cohomology theories, where `ℚ̄_ℓ`-coefficients are not
available.

Notation: `IsWeilNumber q w z` (namespace `Langlands.Cohomology.Weights`)
says that `z ∈ ℂ` is algebraic over `ℚ` and every complex root of its
minimal polynomial has absolute value `q^{w/2}`. `PadicAlgCl ℓ` is Mathlib's
algebraic closure `ℚ̄_ℓ` of `ℚ_ℓ`. For a polynomial `R` and an endomorphism
`a`, `R(a) = aeval a R`. All declarations are in the namespace
`Langlands.Geometry.LambdaAdicConstantFrobeniusPolynomial`.

## Minimal polynomials of Weil numbers

- `isWeilNumber_of_aeval_minpoly_eq_zero`: let `β ∈ ℚ̄_ℓ` be algebraic over
  `ℚ` and `ι₀ : ℚ̄_ℓ → ℂ` a ring homomorphism with `ι₀ β` a Weil number of
  weight `w` for `q`. Then every complex root `z` of the minimal polynomial
  of `β` over `ℚ` is a Weil number of weight `w` for `q`.

  Proof: `ι₀` is injective, so `β` and `ι₀ β` have the same minimal
  polynomial over `ℚ` (`minpoly.algHom_eq`). Since that polynomial is
  irreducible and monic and has `z` as a root, it is also the minimal
  polynomial of `z` (`minpoly.eq_of_irreducible_of_monic`). Hence `z` is
  algebraic, and the roots of its minimal polynomial are those of the
  minimal polynomial of `ι₀ β`, which have absolute value `q^{w/2}`.

## The annihilating polynomial

- `exists_intPolynomial_aeval_adicConstantHPullback_eq_zero`: let `k₀` be a
  finite field, `ℓ` a prime with `ℓ ≠ char k₀`, and `Y` a scheme over
  `Spec k₀` whose structure morphism is proper and smooth. Assume
  `SmoothLisseWeilSheafPurityStatement`. For all `i` and `j > 0` there is
  `Q ∈ ℤ[X]` such that:

  - `(Q ∘ Xʲ)(γ^*) = 0` on `Hⁱ(Ȳ, ℚ̄_ℓ) = AdicConstantH ℓ Ȳ i`, where
    `γ` is the geometric Galois Frobenius `geometricGaloisFrobenius` of the
    geometric fibre `Ȳ` and `γ^* = adicConstantHPullback ℓ γ i` is the
    pullback (so `Q((γ^*)ʲ) = 0`);
  - every complex root of `Q` is a Weil number of weight `i` for `|k₀|ʲ`.

  Proof. weil-conjectures' `WeilSheaf.exists_linearEquiv_adicConstantH_cohomology_adicConstantHPullback`
  gives a `ℚ̄_ℓ`-linear isomorphism `Θ` from `Hⁱ(Ȳ, ℚ̄_ℓ)` to the carrier of
  the Frobenius module `Hⁱ` of the constant Weil sheaf
  `WeilSheaf.adicConstant k₀ ℓ Y`, carrying `γ^*` to its Frobenius `F`.

  1. Every eigenvalue `α` of `F` has `‖ι α‖ = |k₀|^{i/2}` for every
     embedding `ι : ℚ̄_ℓ → ℂ`: apply `hg` to the constant Weil sheaf, which
     is lisse (`WeilSheaf.isLisse_adicConstant`) and punctually pure of
     weight `0` (`WeilSheaf.isPunctuallyPureOfWeight_adicConstant`).
  2. Let `χ` be the characteristic polynomial of `Fʲ` (the space is
     finite-dimensional). Each root `β` of `χ` is an eigenvalue of `Fʲ`, so
     `β = αʲ` for an eigenvalue `α` of `F` (`exists_hasEigenvalue_pow_eq`
     of `Langlands.Geometry.LambdaAdicEigenvalues`). By
     `pureEigenvalueWeilNumber` (`Langlands.Geometry.PureEigenvalueWeilNumber`),
     `α` is algebraic over `ℚ` and `ι (αʲ)` is a Weil number of weight `i`
     for `|k₀|ʲ` for every `ι`; so `β` is algebraic and `ι β` is a Weil
     number.
  3. Let `Q_ℚ ∈ ℚ[X]` be the product, over the roots `β` of `χ` counted
     with multiplicity, of the minimal polynomials of `β` over `ℚ`, and let
     `Q ∈ ℤ[X]` be an integer normalization: `Q = b · Q_ℚ` in `ℚ[X]` for a
     nonzero integer `b` (`IsLocalization.integerNormalization_spec`).
  4. `Q((γ^*)ʲ) = 0`: since `ℚ̄_ℓ` is algebraically closed, `χ` is the
     product of the `X - β`, and each `X - β` divides the minimal polynomial
     of `β`; so `χ` divides the image of `Q_ℚ`, hence that of `Q`, in
     `ℚ̄_ℓ[X]`. By Cayley–Hamilton (`LinearMap.aeval_self_charpoly`),
     `Q(Fʲ) = 0`. The isomorphism `Θ` intertwines `γ^*` and `F`, so it
     intertwines `(Q ∘ Xʲ)(γ^*)` and `Q(Fʲ)` (`map_aeval_apply` of
     `Langlands.Geometry.LambdaAdicTorsionBound`); as `Θ` is injective,
     `(Q ∘ Xʲ)(γ^*) = 0`.
  5. Roots: if `Q(z) = 0` for `z ∈ ℂ`, then `b · Q_ℚ(z) = 0` with `b ≠ 0`,
     so `z` is a root of the minimal polynomial of some root `β` of `χ`.
     Choose a ring homomorphism `ι₀ : ℚ̄_ℓ → ℂ`
     (`PadicAlgCl.nonempty_ringHom_complex`); `ι₀ β` is a Weil number by
     step 2, and `isWeilNumber_of_aeval_minpoly_eq_zero` concludes.
