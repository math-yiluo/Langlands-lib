# Central simple algebras over a totally complex field split at infinity

The module `Langlands.Global.InfiniteAdeleMatrixChart` (namespace
`Langlands.Global.InfiniteAdeleMatrixChart`) proves the following. Let `E` be a totally complex
number field and `A` a central simple `E`-algebra of dimension `n²`. Then
`E_∞ ⊗[E] A ≃ M_n(E_∞)` as `E_∞`-algebras, where `E_∞ = InfiniteAdeleRing E` is the product of
the completions of `E` at its infinite places.

This gives the archimedean charts `InfiniteAdeleRing E ⊗[E] A ≃ₐ M_n(InfiniteAdeleRing E)` of
`Langlands.Shimura.HarrisClozel.IsInfiniteTransfer` and of
`DivisionAlgebraProductTraceComparisonStatement` when `E` is a CM field.

## Declarations

- `isAlgClosed_completion`: for `E` totally complex, the completion `E_v` at every infinite
  place `v` is algebraically closed.
- `nonempty_completion_tensor_equiv_matrix`: if `Module.finrank E A = n ^ 2`, then for every
  infinite place `v` there is an `E_v`-algebra isomorphism `E_v ⊗[E] A ≃ M_n(E_v)`.
- `tensorEquivMatrixOfCharts E A n e`: given such isomorphisms `e v` at all infinite places, the
  `E`-algebra isomorphism `(∀ v, E_v) ⊗[E] A ≃ M_n(∀ v, E_v)` built from them.
- `tensorEquivMatrixOfCharts_tmul_one`: it sends `c ⊗ 1` to the scalar matrix of `c`.
- `nonempty_infiniteAdeleRing_tensor_equiv_matrix`: if `Module.finrank E A = n ^ 2`, there is an
  `InfiniteAdeleRing E`-algebra isomorphism
  `InfiniteAdeleRing E ⊗[E] A ≃ M_n(InfiniteAdeleRing E)`.

## Proofs

At a complex place, `E_v` is isomorphic as a ring to `ℂ`
(`InfinitePlace.Completion.ringEquivComplexOfIsComplex`). Polynomials over `E_v` split because
their images over `ℂ` do. The Library's `CentralSimple.exists_matrix_chart_reducedDegree` splits
`E_v ⊗[E] A` as a matrix algebra of the reduced degree `d` of `A`, and `d = n` because
`dim A = d · d` (`CentralSimple.finrank_eq_reducedDegree_mul_self`).

The global isomorphism is the composite of:

- `(∀ v, E_v) ⊗ A ≃ A ⊗ (∀ v, E_v)`, by commutativity of the tensor product;
- `A ⊗ (∀ v, E_v) ≃ ∀ v, A ⊗ E_v`, since the tensor product commutes with finite products
  (`Algebra.TensorProduct.piRight`);
- the charts at the places, after commuting back to `E_v ⊗ A` and restricting scalars to `E`;
- the identification of a product of matrix algebras with matrices over the product
  (`Matrix.piAlgEquiv`).

Each chart is an `E_v`-algebra map, so `c_v ⊗ 1 = c_v • 1` goes to the scalar matrix `c_v`. Hence
`c ⊗ 1` goes to the scalar matrix `c`, entry by entry. This is exactly the condition for the
`E`-algebra isomorphism to be `E_∞`-linear (`AlgEquiv.ofRingEquiv`).
