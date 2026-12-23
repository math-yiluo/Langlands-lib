# Signed squares and the Casimir of the complexified form

`Langlands.Algebra.SignedCartanCasimirWithForm` uses the namespace
`Langlands.Algebra.SignedCartanCasimir` of [the signed Cartan construction](SignedCartanCasimir.md).
The construction is the linear algebra in the proof of Lemma 33 of Harish-Chandra,
*Two theorems on semi-simple Lie groups* (1966).

## The signed sum

Let `L` be a finite-dimensional real Lie algebra and `B` a symmetric bilinear
form satisfying `B ⁅x, y⁆ z = B x ⁅y, z⁆`. Suppose a linear involution `s`
preserves `B` and `0 < B x (s x)` for `x ≠ 0`.
Then `exists_signed_casimir_with_form` gives a spanning family `X : Fin n → L`
and a set `J : Finset (Fin n)` with `s (X j) = -X j` for `j ∈ J`.
The element

`z = ∑ i, ι(1 ⊗ X i)^2 - 2 • ∑ j ∈ J, ι(1 ⊗ X j)^2`

satisfies `IsComplexCasimir B z` in `UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)`.
This means that `z` is central and equals the Casimir of the nondegenerate
complexification of `B`. The centrality component gives the conclusion of
`exists_signed_casimir`. The construction uses a basis.

## Proof of `exists_signed_casimir_with_form`

1. Let `P = ker (s - 1)` and `K = ker (s + 1)`. The identity
   `x = ½(x + s x) + ½(x - s x)` gives the decomposition. The intersection
   is zero because `s x = x = -x` forces `x = 0`.
2. For `x ∈ P` nonzero, `B x x = B x (s x) > 0`. For `x ∈ K` nonzero,
   `-B x x = B x (s x) > 0`. For `x ∈ P`, `y ∈ K`, `B x y = B (s x) (s y) = -B x y`, so
   `B x y = 0`.
3. Take a `B`-orthonormal basis of `P` and a `(-B)`-orthonormal basis of `K`
   (`exists_orthonormal_basis_of_pos`), combine them through
   `Submodule.prodEquivOfIsCompl` into a basis of `L` indexed by `Fin p ⊕ Fin k`, and reindex it
   by `finSumFinEquiv` to a basis `b` indexed by `Fin (p + k)`. Let `J` be the indices coming from
   `K`, and `ε i = -1` for `i ∈ J`, `ε i = 1` otherwise. Then
   `B (b i) (b j) = if i = j then ε i else 0`.
4. To see that `B` is nondegenerate, suppose `B x y = 0` for all `y`. Then `B x (s x) = 0`, so
   `x = 0`. Symmetry gives the result on the right. The `B`-dual basis of `b` is `ε i • b i`
   because both have the same coordinates in the dual basis by
   `LinearMap.BilinForm.dualBasis_repr_apply` and step 3.
5. Hence the Casimir image `Langlands.Algebra.LieCasimir.casimirImage B hB b realGenerator`
   equals `∑ i, ε i • ι(1 ⊗ b i)^2`, which by `sum_signed_eq` is the required signed sum. By
   `Langlands.Algebra.LieCasimir.casimirImage_commutes_generator` (uses only invariance and
   nondegeneracy) it commutes with every `realGenerator x`, so it is central by
   `mem_center_of_commute_real`.
6. `X = b` spans `L` (`Basis.span_eq`), and each `X j` with `j ∈ J` is a vector of the basis of
   `K`, so `s (X j) = -X j`.
7. `isComplexCasimir_image` identifies the image in step 5 with the
   complex Casimir. In the extended basis the Gram matrix is obtained
   by applying the scalar inclusion to each entry. Its determinant is
   therefore nonzero. Pairing with the extended basis shows that the
   dual basis also extends by scalars. Substituting in
   `LieCasimir.casimir_eq_sum` gives exactly the real basis formula
   evaluated by `realGenerator`.
