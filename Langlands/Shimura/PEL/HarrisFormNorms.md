# Relative reduced norms on the rational Harris algebra

The original Harris involution is linear over the fixed field `E`.
`harrisFixedFieldInvolution` gives it the type used by Landherr's
theorem. The scalar extension over \(\mathbb Q\) is the same algebra
as the scalar extension over `E` with coefficients in
`E ⊗[ℚ] R`. The scalar equivalence respects the extended involutions.

The relative center is `F ⊗[E] (E ⊗[ℚ] R)`. Its canonical equivalent
presentation `R ⊗[ℚ] F` gives the map into `R ⊗[ℚ] A`. The original
involution on the larger algebra restricts there to quadratic
conjugation.

`harrisRelativeNorm` takes the reduced norm after the first scalar
equivalence. The relative reduced norm theorem carries the original
involution to quadratic conjugation. Scalars have reduced norm equal
to their \(n\)-th power, and the norm of an original algebra element
is the scalar extension of its reduced norm in `F`. The evaluation
maps change the coefficients to a fixed-field algebra and commute
with the involutions and the relative reduced norm. They apply in
particular to projections onto the local completions.

These are scalar-extension identifications for the reduced norms of
the symmetric units used in R. E. Kottwitz, *Points on some Shimura
varieties over finite fields* (1992), §§7–8, printed pp. 393–394 and
398–400.
