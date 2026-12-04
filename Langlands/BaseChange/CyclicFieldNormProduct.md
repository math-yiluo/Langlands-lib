# The field norm of a cyclic extension as a product of conjugates

The module `Langlands.BaseChange.CyclicFieldNormProduct` (namespace `Langlands.BaseChange`)
proves two algebraic facts about a field `E` over a field `F` with `IsCyclicAlgebra σ l`:
`E` has dimension `l` over `F`, `σ` has order `l`, and the elements fixed by `σ` are those of
`F`.

## Statements

- `IsCyclicAlgebra.norm_eq_prod_powers`: for every `x : E`,
  `algebraMap F E (Algebra.norm F x) = ∏ i ∈ Finset.range l, (σ ^ i) x`.
  This is the classical formula `N_{E/F}(x) = x · σ(x) ⋯ σ^{l-1}(x)` for a cyclic Galois
  extension with generator `σ`.
- `IsCyclicAlgebra.isNormAssociated_rankOne`: for every unit `x : Eˣ`, the scalar matrix
  `scalar x` in `GL_1(E)` is associated, in the sense of `IsNormAssociated σ l`, with the
  scalar matrix of `Algebra.norm F x` in `GL_1(F)`. `IsNormAssociated σ l δ γ` says that the
  cyclic norm `cyclicNorm σ l δ = δ · δ^σ ⋯ δ^{σ^{l-1}}` is conjugate in `GL_n(E)` to the base
  change of `γ` (Henniart–Lemaire, I.1.2).

## Proofs

For the norm formula, the Library theorem `IsCyclicAlgebra.isGalois` shows that `E/F` is
Galois. The map `i ↦ σ ^ i` on `Fin l` is injective because `σ` has order `l`
(`pow_injOn_Iio_orderOf`). It is bijective onto the automorphism group because both sides have
`l = [E : F]` elements (`IsGalois.card_aut_eq_finrank`). Mathlib's
`Algebra.norm_eq_prod_automorphisms` writes the norm as the product over all automorphisms, and
reindexing along this bijection gives the product over `Finset.range l`.

For rank one, a private lemma computes the determinant of `cyclicNorm σ l (scalar x)` as
`∏ i ∈ Finset.range l, (σ ^ i) x` by induction on `l` with `cyclicNorm_succ`. The determinant
of the entrywise conjugate `entrywiseAut (σ ^ l) 1 (scalar x)` is `(σ ^ l) x`. The norm
formula identifies this product with the image of `Algebra.norm F x`, which is the determinant
of the base change of the scalar matrix of the norm. A matrix in `GL_1` is the scalar matrix of
its determinant, so the determinant is injective on `GL_1(E)`. Hence the cyclic norm equals the
base-changed matrix, and the conjugating element `1` witnesses the association.

## Sources

The product formula for the norm of a finite Galois extension is standard Galois theory. Here
it is derived from Mathlib's `Algebra.norm_eq_prod_automorphisms` as described above. The
notion of associated elements follows Henniart and Lemaire (2011), I.1.2, literature ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, as recorded in the
docstring of `IsNormAssociated` in `Langlands.BaseChange.Norm`.

The rank-one norm identity uses `RankinSelberg.scalar_determinant_rankOne`. [The determinant in rank one](../Group/GL/RankOneDeterminant.md)
