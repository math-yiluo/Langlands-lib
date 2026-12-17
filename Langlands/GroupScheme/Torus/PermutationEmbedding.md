# Embedding a torus over a prescribed splitting field

`IsSplitTorus.exists_mono_permTorus` takes any finite Galois extension `E/k` with `T_E`
split. It gives a finite type `J` with decidable equality and a homomorphism from `T` to
`permTorus k E J` monic on underlying objects over `Spec k`.

The notation for the permutation lattice and its torus is that of
[`InducedEmbedding`](InducedEmbedding.md). The application to z-extensions is in
[`RegularKernelProof`](../../Endoscopy/LocalDuality/RegularKernelProof.md).

## Proof

1. **Splitting.** The given splitting of `T_E` supplies an isomorphism to a split torus
   with a finite index type `J`. Transporting the standard basis of `J → ℤ` gives a basis `b`
   of the character lattice `X^*(T_E)`. Write `ρ` for the Galois action on `X^*(T_E)`
   (`characterLattice.galoisRepresentation`).
2. **An equivariant surjection of lattices.** Put `R := permTorus k E J` and let `eR` identify
   `X^*(R_E)` with `Coord k E J → ℤ`. Define `F : X^*(R_E) →+ X^*(T_E)` as `sumMap ρ b ∘ eR`.
   It sends the basis vector at the coordinate `(i, τ)` to `gal(τ) · b i`.
   * `F` is Galois-equivariant, by `permTorus_equiv_galois` and `sumMap_permRep`.
   * `F` is surjective, by `sumMap_surjective_of_basis`.
3. **Descent of the dual map.** `R_E` is split (`permTorus_isSplit`), so the published
   `IsSplitTorus.existsUnique_hom_of_equivariant_characterMap` applies to `F`. It gives a
   `k`-homomorphism `φ : T ⟶ R` whose base change pulls back every character `χ` of `R_E` to
   `F χ`.
4. **`φ` is a monomorphism.** Let `x y : U ⟶ T.X` with `x ≫ φ = y ≫ φ`. Pullback along
   `Spec E → Spec k` is faithful (`GaloisCocharacterDescent.faithful_algebraPullback`), so it
   suffices to show that the base changes `x_E` and `y_E` agree. Characters of the split
   torus `T_E` separate points (`IsSplitTorus.point_ext_characters`). Every character of `T_E`
   has the form `F χ'`, by surjectivity of `F`, and `F χ'` is the composite of the base change
   of `φ` with `χ'`. Since `x ≫ φ = y ≫ φ`, the points `x_E` and `y_E` agree after composing
   with every character, so `x_E = y_E`.

The ambient torus is induced by `InducedEmbedding.permTorus_isInduced`.
