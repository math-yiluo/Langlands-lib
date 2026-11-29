# The Artin–Schreier–Lang character of `Gal(Ω/k((t)))`

Let `k₀` be a finite field with `q = Nat.card k₀` elements, `k` a field with `Algebra k₀ k`,
`X = LaurentSeries k` and `Ω = SeparableClosure X`; write `c/t` for `HahnSeries.single (-1) c`.
The module `Langlands.Correspondence.Laumon.ArtinSchreierBreak` defines, by
`Classical.epsilon`, a root `u = artinSchreierRoot k₀ k c` of the Artin–Schreier–Lang equation
`u^q − u = c/t`, an element `a_σ = artinSchreierTranslation k₀ k c σ ∈ k₀` for each
`σ ∈ Gal(Ω/X)`, and the value `artinSchreierValue k₀ k ψ c σ = ψ(−a_σ)`. Its Markdown page
explains these definitions and the convention `ψ⁻¹` of Laumon (1987), Exemple (2.1.2.8), p. 154.
This module proves that the choices satisfy their intended specifications and assembles the
values into a homomorphism. All declarations are in the namespace `Langlands.Henniart.Laumon`.

## The root and the translations

- `artinSchreierConstMap k₀ k : k₀ →+* Ω` is the embedding of `k₀` through the constant Laurent
  series, `a ↦ HahnSeries.C (algebraMap k₀ k a)`; `algEquiv_artinSchreierConstMap` says that
  every `σ ∈ Gal(Ω/X)` fixes its image.
- `artinSchreierRoot_spec`: `u^q − u = c/t`. A solution exists by
  `Langlands.FieldTheory.exists_pow_card_sub_eq` (the Lang polynomial is separable and `Ω` is
  separably closed), so the `Classical.epsilon` choice satisfies the equation.
- `algEquiv_pow_card_sub`: an automorphism over `X` maps a solution of `w^q − w = c/t` to a
  solution.
- `artinSchreierTranslation_spec`: `σ u = u + a_σ`. Since `σ u` and `u` both solve the equation,
  `Langlands.FieldTheory.exists_eq_sub_of_pow_card_sub_eq` gives `a ∈ k₀` with `σ u − u = a`, so
  the `Classical.epsilon` choice satisfies the specification.
- `artinSchreierTranslation_eq_of_apply_eq`: `a_σ` is the unique `b ∈ k₀` with `σ u = u + b`,
  by injectivity of `artinSchreierConstMap`. Consequences: `artinSchreierTranslation_one`
  (`a_1 = 0`), `artinSchreierTranslation_mul` (`a_{στ} = a_σ + a_τ`, as `σ` fixes the
  constants) and `artinSchreierTranslation_eq_zero_of_apply_eq` (`σ u = u` gives `a_σ = 0`).
- `apply_eq_add_artinSchreierTranslation`: every solution `w` of `w^q − w = c/t` satisfies
  `σ w = w + a_σ`, since `w = u + b` with `b` in the image of `k₀`.
- `artinSchreierTranslation_sub`: `a_σ(c − c') = a_σ(c) − a_σ(c')`. The difference
  `u_c − u_{c'}` solves the equation for `c − c'`, because the `q`-th power is additive
  (`Langlands.FieldTheory.sub_pow_card_of_ringHom`) and `HahnSeries.single` is additive; the
  previous item then computes `σ(u_c − u_{c'})` in two ways.

## The character

For a commutative monoid `E` and an additive character `ψ : AddChar k₀ E`:

- `artinSchreierCharacter k₀ k ψ c : Gal(Ω/X) →* Eˣ` sends `σ` to the unit `ψ(−a_σ)` with
  inverse `ψ(a_σ)` (`addChar_neg_mul_self`, `addChar_mul_neg_self`); it is multiplicative by
  `artinSchreierTranslation_mul`. `artinSchreierCharacter_apply` gives its value.
- `artinSchreierCharacter_apply_eq_value`: for `E = PadicAlgCl ℓ` its values are
  `artinSchreierValue k₀ k ψ c σ`, by definition.
- `eq_artinSchreierCharacter`: every homomorphism `Gal(Ω/X) →* (PadicAlgCl ℓ)ˣ` with these
  values is `artinSchreierCharacter k₀ k ψ c`.
- `stabilizer_le_ker_artinSchreierCharacter`, `isOpen_ker_artinSchreierCharacter`: the kernel
  contains the stabilizer of `u`, which is open for the Krull topology (Mathlib's
  `stabilizer_isOpen_of_isIntegral`), so the kernel is open.
- `artinSchreierCharacter_mul_inv`: `χ_c χ_{c'}⁻¹ = χ_{c − c'}`, from
  `artinSchreierTranslation_sub`.

The proofs use only the Lang equation; no irreducibility or ramification is involved, and the
statements hold for every `c ∈ k`, including `c = 0`.

## Sources

- Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, `laumon-1987-fourier-weil`, SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`, Exemple (1.1.3),
  pp. 138–139 (the Lang isogeny and its kernel), and Exemple (2.1.2.8), p. 154 (the character
  `ψ⁻¹` of the Artin–Schreier covering).

The module imports `Langlands.Correspondence.Laumon.ArtinSchreierBreak` and
`Langlands.FieldTheory.FiniteFieldLangKernel`.
