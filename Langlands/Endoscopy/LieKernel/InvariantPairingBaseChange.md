# Invariant pairings from invariant forms over an extension field

Let `K / F` be a field extension with `F` infinite, and let `M` be an affine group scheme over `F`,
locally of finite type. A `Pairing M` is a symmetric nondegenerate bilinear form on the rational
Lie algebra `Lie(M)(F)` that is invariant under the adjoint action of `M(F)`. The module shows how
to obtain such pairings from invariant forms over `K` whose values on prescribed pairs of rational
vectors are rational.

This construction works for `F K : Type u` and prescribes rational values by specialization.
For Galois descent from a Weyl-invariant toral form in `Type`, see
`Langlands.Endoscopy.LieKernel.PairingDescent.exists_pairing`. The two constructions use the
same compatibility of the adjoint action with base change.

## Declarations

- `exists_pairing_of_extension [Infinite F] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  D hsymm hD hinv x y r h`: let `D` be a `K`-bilinear form on `Lie(M)(K)` that is symmetric
  (`hsymm`), nondegenerate (`hD`) and invariant under `adjoint M K g` for every
  `g : AffinePoints M K` (`hinv`). Let `x y : I → Lie(M)(F)` and `r : I → F`, for an arbitrary
  index type `I`, satisfy `D (x_i ⊗ 1) (y_i ⊗ 1) = r_i` for every `i` (`h`, with `x_i ⊗ 1` written
  `lieKernelMapLinear M (Algebra.ofId F K) (x i)`). Then there is `P : Pairing M` with
  `P.form (x i) (y i) = r i` for every `i`.
- `baseChange_form_adjoint D hinv g x y`: let `κ = kernelBaseChangeLinearEquiv F K M K` be the
  identification of `Lie(M_K)(K)` with `Lie(M)(K)`. If a form `D` on `Lie(M_K)(K)` is invariant
  under `adjoint M_K K g` for every `g : AffinePoints M_K K`, the pulled-back form
  `D.compl₁₂ κ.symm κ.symm` on `Lie(M)(K)` is invariant under `adjoint M K g` for every
  `g : AffinePoints M K`.
- `form_baseChange_adjoint D hinv g x y`: conversely, if a form `D` on `Lie(M)(K)` is invariant
  under `adjoint M K g` for every `g : AffinePoints M K`, the form `D.compl₁₂ κ κ` on
  `Lie(M_K)(K)` is invariant under `adjoint M_K K g` for every `g : AffinePoints M_K K`.
- `exists_pairing_of_baseChange [Infinite F] … D hsymm hD hinv x y r h`: the analogue of
  `exists_pairing_of_extension` for a symmetric nondegenerate form `D` on `Lie(M_K)(K)` invariant
  under `M_K(K)`, with conditions `D (κ⁻¹ (x_i ⊗ 1)) (κ⁻¹ (y_i ⊗ 1)) = r_i`.

## Proofs

`exists_pairing_of_extension` applies `exists_invariant_form_of_extension`
(module `Langlands.GroupScheme.Lie.RationalInvariantForm`) to `D`. Its invariance hypothesis asks
for invariance under the images in `M(K)` of the points of `M(F)`, which is a special case of
`hinv`. That gives a symmetric nondegenerate `Ad(M(F))`-invariant form on `Lie(M)(F)` with the
prescribed values, which is packaged as a `Pairing M`.

For `baseChange_form_adjoint`, `κ` intertwines `adjoint M_K K g` with `adjoint M K g'`, where `g'`
is the image of `g` under the base change identification `affineBaseChangeEquiv F K M K` of points
(`kernelBaseChangeLinearEquiv_adjoint`). Hence
`κ⁻¹ (adjoint M K g z) = adjoint M_K K (g'') (κ⁻¹ z)` with `g''` the preimage of `g`, and invariance
of `D` under `g''` gives the claim. `form_baseChange_adjoint` uses the same intertwining relation
directly: `κ (adjoint M_K K g x) = adjoint M K g' (κ x)`.

For `exists_pairing_of_baseChange`, the pulled-back form `D.compl₁₂ κ.symm κ.symm` is symmetric
because `D` is, nondegenerate because `κ` is bijective (a vector `a` orthogonal to everything has
`κ⁻¹ a` orthogonal to everything, so `κ⁻¹ a = 0`), and invariant by `baseChange_form_adjoint`; its
values on the pairs `(x_i ⊗ 1, y_i ⊗ 1)` are the given ones. Then `exists_pairing_of_extension`
applies.
