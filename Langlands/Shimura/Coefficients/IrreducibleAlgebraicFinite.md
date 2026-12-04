# Irreducible algebraic representations are finite-dimensional

Let `σ` be an involution of a finite-dimensional algebra `A` over a field
`K`, and let `ρ` be an algebraic representation of the similitude group of
`σ` on a `K`-vector space `W`, in the functor-of-points form
`AlgebraicRepresentation`. No finiteness of `W` is assumed.

`AlgebraicRepresentation.finite_of_isIrreducible` proves: if, for some
field `T` containing `K`, the points of the similitude group over `T` act
irreducibly on `T ⊗_K W`, then `W` is finite-dimensional over `K`.

This is the local finiteness of algebraic representations (every vector
lies in a finite-dimensional subspace that the universal point maps into
its scalar extension), combined with irreducibility.

## Proof

Fix a basis of `A`, giving the coordinate ring `O` of the similitude group
(`similitudeCoordinateRing`) and its universal point `universalSimilitude`
over `O`.

1. Since `T ⊗_K W` is nonzero (an irreducible representation is
   nontrivial), some `w ∈ W` has `1 ⊗ w ≠ 0`.
2. The universal point sends `1 ⊗ w` to an element of `O ⊗_K W`, which is a
   finite sum of pure tensors. So it lies in the image of `O ⊗_K W₀` for a
   finite-dimensional subspace `W₀ ⊆ W`
   (`TensorProduct.exists_finite_submodule_right_of_setFinite`).
3. Every point `g` over `T` is the image of the universal point under the
   algebra map `O → T` that `g` determines (`similitudeHom`). By
   naturality of `ρ` (`act_one_tmul`), `g` sends `1 ⊗ w` into the image of
   `T ⊗_K W₀`.
4. The `T`-span of the orbit of `1 ⊗ w` is stable under all points, so it
   is a subrepresentation. It is nonzero, so by irreducibility it is all
   of `T ⊗_K W`. By step 3 it lies in the image of `T ⊗_K W₀`, so the map
   `T ⊗_K W₀ → T ⊗_K W` is surjective.
5. A field extension `T` of `K` is faithfully flat over `K`, so the
   inclusion `W₀ → W` is surjective
   (`Module.FaithfullyFlat.lTensor_surjective_iff_surjective`). Hence
   `W = W₀` is finite-dimensional.
