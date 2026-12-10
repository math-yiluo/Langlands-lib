# Pure eigenvalues are Weil numbers: proof

The module `Langlands.Geometry.PureEigenvalueWeilNumber` proves the proposition
`PureEigenvalueWeilNumberStatement` of
[LambdaAdicWeilSheaf](LambdaAdicWeilSheaf.md):

```lean
theorem pureEigenvalueWeilNumber : PureEigenvalueWeilNumberStatement
```

Let `ℓ` be a prime, `q > 1`, `w ∈ ℤ` and `α ∈ ℚ̄_ℓ = PadicAlgCl ℓ` with
`‖ι α‖ = q ^ (w / 2)` for every field embedding `ι : ℚ̄_ℓ →+* ℂ`. The theorem
states that `α` is algebraic over `ℚ` and that, for every `j` and every `ι`,
`ι (α ^ j)` is a Weil number of weight `w` for `q ^ j` in the sense of
`Langlands.Cohomology.Weights.IsWeilNumber`: it is algebraic over `ℚ` and every
complex root of its minimal polynomial over `ℚ` has absolute value
`(q ^ j) ^ (w / 2)`. This is the passage from purity of weight `w` for every
embedding `ι` to Weil numbers.

The proof uses only the field theory of `ℚ̄_ℓ` and `ℂ`; the main input is that
both are algebraically closed of characteristic zero and of cardinality `𝔠`
(package weil-conjectures, `WeilConjectures.Mathlib.NumberTheory.Padics.Complex`).

## Transcendental elements

`padicAlgCl_exists_ringEquiv_complex_apply_eq_of_transcendental`: if `α ∈ ℚ̄_ℓ`
and `z ∈ ℂ` are both transcendental over `ℚ`, some field isomorphism
`ι : ℚ̄_ℓ ≃+* ℂ` has `ι α = z`.

Since `α` and `z` are transcendental, evaluation at them embeds `ℚ[X]` into
`ℚ̄_ℓ` and into `ℂ`, so (`IsFractionRing.liftAlgHom`) both receive
`F = FractionRing ℚ[X]`, with `X ↦ α` and `X ↦ z`. The field `F` is countable
(`IsFractionRing.cardinalMk`, `Polynomial.cardinalMk_le_max`), `ℚ̄_ℓ` is
uncountable and equipotent to `ℂ` (`PadicAlgCl.mk_eq_continuum`,
`Cardinal.mk_complex`). The package lemma `IsAlgClosed.exists_ringEquiv_extend`
then extends the embedding `F → ℂ` to an isomorphism `ι : ℚ̄_ℓ ≃+* ℂ` compatible
with `F → ℚ̄_ℓ`; evaluating at the class of `X` gives `ι α = z`.

## Algebraicity

Suppose `α` is transcendental. Choose any isomorphism `ι₀ : ℚ̄_ℓ ≃+* ℂ`
(`PadicAlgCl.nonempty_ringEquiv_complex`). Then `ι₀ α` is transcendental, since
`ι₀` is an injective `ℚ`-algebra map (`isAlgebraic_algHom_iff`), and so is
`2 · ι₀ α` (otherwise `ι₀ α = 2⁻¹ · (2 · ι₀ α)` would be algebraic). By the
previous step some `ι` has `ι α = 2 · ι₀ α`. The hypothesis applied to `ι₀` and
to `ι` gives `q ^ (w / 2) = 2 · q ^ (w / 2)`, impossible as `q ^ (w / 2) > 0`.

## Weil numbers

Let `j ∈ ℕ` and `ι` be given. As `α` is algebraic, so is `β = α ^ j`, which is
therefore integral over `ℚ`, and so is `ι β`. Since `ι` is an injective
`ℚ`-algebra map, `ι β` and `β` have the same minimal polynomial over `ℚ`
(`minpoly.algHom_eq`). Every complex root `z'` of this polynomial is `ι' β` for
some embedding `ι'` (`PadicAlgCl.exists_ringHom_complex_apply_eq`), so
`‖z'‖ = ‖ι' α‖ ^ j = (q ^ (w / 2)) ^ j = (q ^ j) ^ (w / 2)`, which is
`HasComplexWeight (q ^ j) w z'`.
