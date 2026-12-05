# A finite Galois extension containing two given finite separable extensions

`Langlands.FieldTheory.exists_finiteGalois_containing` states that for finite
separable extensions `ℓ/k` and `K₀/k` there is a finite Galois extension `K/k`
with `k`-algebra embeddings of both. The statement provides `Algebra ℓ K` and
`Algebra K₀ K` with the scalar towers `IsScalarTower k ℓ K` and
`IsScalarTower k K₀ K`.

The proof works in the algebraic closure `Ω` of `ℓ`, which is an algebraic
closure of `k` because `ℓ/k` is algebraic. The field `ℓ` embeds into `Ω` by
the scalar tower, and `K₀` embeds by `IsAlgClosed.lift`. The images are finite
separable intermediate fields, and so is their compositum. Its normal closure
`IntermediateField.normalClosure k E Ω` in the normal extension `Ω/k` is
finite (`normalClosure.is_finiteDimensional`) and Galois
(`IsGalois.normalClosure_of_isSeparable`). Both images lie in it by
`IntermediateField.le_normalClosure`.

This is the standard existence of a common finite Galois extension, for
instance the Galois closure of a compositum.
