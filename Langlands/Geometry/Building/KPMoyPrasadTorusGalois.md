# Coefficient conjugation on a torus isomorphic to a base change

Let `F` be a nonarchimedean local field, `K` its maximal unramified
extension and `O` the integers of `K`. This module transports the
coefficient equivariance of the weakly induced torus comparison along an
isomorphism of an affine `K`-torus `T` with the unramified base change of
an affine `F`-torus `S`, the base change being affine as well.

- `genericLie_map_baseChange_galoisConjugate`: for a homomorphism `q`
  of group schemes over `F` with affine structure morphisms, the
  differential of its base change to `K` commutes with coefficient
  conjugation `genericLieGaloisConjugate` on generic Lie algebras. It
  restates `Lie.baseChangeGaloisEquiv_target` on the tangent spaces of the
  base changes (private lemma `targetMapLinear_baseChangeGaloisEquiv`).
- `minimalCongruentMoyPrasadOfWeaklyInduced_map_mk`: naturality of the
  comparison `minimalCongruentMoyPrasadOfWeaklyInduced` of Kaletha–Prasad
  Proposition B.6.9 on representatives. If a homomorphism `f : T → V` of
  affine weakly induced tori is given and the class of `z` corresponds to
  the class of `X`, then the class of the image of `z` corresponds to the
  class of the differential of `f` at `X`. This combines
  `minimalCongruentMoyPrasadOfWeaklyInduced_natural` with the given
  equation.
- `torusConjugate` and `torusLieConjugate` transport the coefficient
  conjugation `rationalConjugate F K S σ` on points and
  `genericLieGaloisConjugate S σ` on tangents to `T` along a fixed
  isomorphism `q : T ≅ S_K`.
- `torusConjugate_mem`: the transported conjugation preserves the minimal
  congruent points of depth `r`. Functoriality of the minimal congruent
  filtration (`minimalCongruentFunctoriality`) moves the point to `S_K` and
  back, and `minimalCongruentGaloisStable` gives the Galois stability on
  `S_K`.
- `minimalCongruentMoyPrasadOfWeaklyInduced_torusConjugate`: assume
  `WeaklyInducedMoyPrasadGaloisStatement`, the coefficient equivariance of
  the comparison for weakly induced unramified base changes of tori over
  `F`. For a weakly induced `T` with `q : T ≅ S_K`, depths
  `0 < r ≤ s ≤ 2r` and `σ ∈ Gal(K/F)`, suppose the comparison sends the
  class of `z ∈ T(K)_r` to the class of `X ∈ 𝔱(K)_r`. Then the transported
  conjugate of `X` lies in the depth-`r` Lie lattice and the comparison
  sends the class of the transported conjugate of `z` to its class.

  The proof first moves the pair `(z, X)` to `S_K` by the naturality
  lemma along `q`, using `IsWeaklyInducedTorus.of_iso` for `S_K`. It then
  applies the assumed equivariance there and moves the conjugate pair back
  along `q⁻¹` by the naturality lemma again. The statement's torus
  hypothesis for `S_K` is `IsTorus.baseChange hS`. It differs from the
  local hypothesis only as a proof term, so the premises are matched at
  reducible transparency.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Proposition B.6.9 (printed pp. 673–675, PDF pp. 704–706) gives the natural
comparison for weakly induced tori. The proof of Theorem 13.5.1 (printed
pp. 475–476, PDF pp. 506–507) uses its equivariance over `K` on the torus
factor of the depth group.
