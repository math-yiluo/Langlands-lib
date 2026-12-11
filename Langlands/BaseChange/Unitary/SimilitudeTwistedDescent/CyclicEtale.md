# Semilinear determinants over cyclic étale algebras

Let `F` be a field and `E` a commutative `F`-algebra with an automorphism `σ` such that
`IsCyclicAlgebra σ l` holds: `E` is finite and reduced over `F` of dimension `l`, `σ` has order
`l`, and the fixed points of `σ` are `F`. Such an `E` is a finite étale algebra, a product of
copies of one cyclic field extension, and it need not be a field. Algebras of this kind carry
the twisted conjugation of cyclic base change [Labesse, Astérisque 257 (1999), pp. 90–91].

The Library module `Langlands.BaseChange.CyclicSemilinearDeterminant` computes the determinant
of a semilinear defect `1 - A ∘ σ` when `E` is a field. Its proof uses the Galois splitting
`E ⊗[F] E ≅ E^l`. This module proves that splitting directly for cyclic étale algebras and
repeats the determinant computation for them.

## Weighted cyclic defects over a commutative ring

`Langlands.Algebra.weightedCycleDefect' A` is the endomorphism
`x ↦ (x i - A i (x (i + 1)))_i` of `Fin d → V` for weights `A i ∈ End_K V`, with indices read
cyclically. `det_weightedCycleDefect'` states that for a finite free module `V` over a
commutative ring `K` its determinant is `det (1 - A 0 A 1 ⋯ A d)`. The proof is induction on
the number of weights. One block-triangular change of variables merges the last two weights.
Block-triangular determinants are computed with `Matrix.det_fromBlocks_zero₂₁`. The Library's
`Algebra.det_weightedCycleDefect` proves the same identity over a field.

## The splitting of `E ⊗[F] E`

- `IsCyclicAlgebra.eq_zero_of_forall_pow_mem`: an element `x` with `σ^i(x) ∈ p` for every `i`
  and one maximal ideal `p` is zero. `E` is Artinian, so it is the product of its residue
  fields (`IsArtinianRing.equivPi`). The idempotent `e` of the `σ`-orbit of `p` in the
  maximal spectrum is fixed by `σ`, so it lies in `F`. Being a nonzero idempotent, it is `1`.
  Hence the orbit is the whole maximal spectrum, and `x` lies in every maximal ideal.
- `IsCyclicAlgebra.span_pow_sub_pow_eq_top`: for `i ≠ j` below `l`, the elements
  `σ^i(b) - σ^j(b)` generate the unit ideal. Otherwise they lie in a maximal ideal `p`. The
  previous item, applied to `σ^i(b) - σ^j(b)`, then gives `σ^i = σ^j`, which contradicts
  `orderOf σ = l`.
- `cyclicTensorHom σ l : E ⊗[F] E →ₐ[E] (Fin l → E)` is `a ⊗ b ↦ (a σ^i(b))_i`
  (`cyclicTensorHom_tmul`).
- `IsCyclicAlgebra.surjective_cyclicTensorHom`: for `k ≠ j` write
  `1 = Σ c_b (σ^k(b) - σ^j(b))`. The element `Σ (c_b ⊗ b - c_b σ^j(b) ⊗ 1)` has image `1`
  at `k` and `0` at `j`. The product over `j ≠ k` of these images is the standard idempotent
  at `k`, and the standard idempotents span `E^l` over `E`.
- `IsCyclicAlgebra.bijective_cyclicTensorHom`: both sides are free of rank `l` over `E`, and a
  surjective endomorphism of a finite module over a commutative ring is injective
  (`OrzechProperty.injective_of_surjective_endomorphism`).
- `IsCyclicAlgebra.cyclicTensorEquiv` is the resulting `E`-algebra isomorphism.
  `IsCyclicAlgebra.cyclicEtaleCoordinates h ι : E ⊗[F] (ι → E) ≃ₗ[E] (Fin l → ι → E)` applies
  it coordinatewise, with `c ⊗ x ↦ (c σ^i(x j))_(i, j)` (`cyclicEtaleCoordinates_tmul`).

## The determinant

`coordinateAut σ ι` is the `F`-linear map of `ι → E` that applies `σ` to each coordinate.

`IsCyclicAlgebra.det_semilinearDefect`: for a matrix `A` over `E`,

`algebraMap F E (det_F (1 - A ∘ coordinateAut σ ι)) = det (1 - A σ(A) ⋯ σ^(l-1)(A))`,

where `σ^i(A)` is `A.map (σ ^ i)` and the product runs over exponents `0, …, l - 1` in this
order. The proof follows the field case. Base change to `E` does not change the determinant
(`LinearMap.det_baseChange`). In the coordinates `cyclicEtaleCoordinates` the base-changed map
becomes the weighted cyclic defect with weights `σ^i(A)`, and `det_weightedCycleDefect'`
evaluates it.
