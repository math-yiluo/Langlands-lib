# Specializing a matrix splitting

Let `A` be an algebra over a field `F` and let `e` be an `F`-algebra map from
a commutative `F`-algebra `R` into a field `K`. Suppose `s` identifies `R ⊗[F] A`
with the full matrix algebra over `R` on a finite index set. `specializedSplitting`
restricts `s` to `A`, applies `e` to the entries and extends the resulting map to
`K ⊗[F] A` by `AlgHom.liftEquiv`.

`specializedSplitting_map` proves compatibility with entrywise evaluation on
all of `R ⊗[F] A` by checking pure tensors and sums. If the index set is nonempty
and `u` is a splitting over `K`, `exists_conj_specializedSplitting` gives one
invertible matrix `U` such that for every `x`

$$u((e \otimes 1)x)=U e(s(x)) U^{-1}.$$

## Origin and proof

This is a consequence of matrix algebra simplicity and
`Langlands.MatrixAlgebra.exists_unit_conj_of_charts`. Composing the specialized
map with the inverse of `u` gives an endomorphism of the matrix algebra over `K`.
It is injective by simplicity and surjective by finite dimensionality. This
upgrades the specialization to a splitting and allows the inner conjugacy theorem
to apply. In particular the argument accommodates evaluation of infinite adeles
in a complex completion.
