# Semilinear endomorphisms of a separable closure

Let `Ω` be a separably closed field that is separable over a subfield `F`. Let
`μ` be a ring endomorphism of `Ω` and `μF` an automorphism of `F` with
`μ ∘ (F → Ω) = (F → Ω) ∘ μF`. Then `μ` is bijective.

- `Langlands.FieldTheory.surjective_of_comp_algebraMap` proves surjectivity.
  For `y ∈ Ω`, its minimal polynomial `P` over `F` is separable. So is the
  polynomial `Q` obtained from `P` by applying `μF⁻¹` to the coefficients and
  mapping to `Ω`. Applying `μ` to the coefficients of `Q` gives `P` back, so `y`
  is a root of the image of `Q` under `μ`. Since `Ω` is separably closed, `Q`
  splits in `Ω`, so `y` lies in the range of `μ`.
- `Langlands.FieldTheory.bijective_of_comp_algebraMap` adds injectivity. This
  holds for any ring homomorphism out of a field.

This is the standard argument that an embedding of a separable closure into
itself over an automorphism of the base is onto, as in the proof that separable
closures are unique up to isomorphism.
