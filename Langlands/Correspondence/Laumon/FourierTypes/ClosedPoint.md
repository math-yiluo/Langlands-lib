# Closed point data and the punctual Fourier formulas

Let `k` be a finite field and `ℓ` a prime distinct from its characteristic. Given a closed
immersion `i : Z ↪ A¹_k` over `k` with `Z` finite over `k` and a Weil sheaf `E` on `Z`,
pull the first projection of the affine plane back along `i` to construct the point datum.
Pasting with the product square of the plane shows that the second projection is the base change
of `Z → Spec k`, so it is finite. This realizes the product in Laumon (1.4.2), pp. 148–149,
when `Z` is a closed point.

For a closed immersion, the derived direct image with proper support agrees with the derived
ordinary direct image. The latter has degree-zero cohomology `i_* E`, and quasi-finiteness and
the lower bound on the direct image give vanishing in the other degrees. Thus `P.punctual`
is isomorphic to `i_* E` placed in degree zero.

Given a simple Weil sheaf of finite support, choose a dense open disjoint from its support
and take the finite reduced closed complement `i`. In the localization triangle the open
term vanishes, so the original complex is isomorphic to the proper direct image of its
restriction along `i`. The counit for `i^* ⊣ i_*` is an isomorphism, making `i_*` fully
faithful. Since `i_*` preserves monomorphisms and its value is simple, the restriction
is simple.

For any additive character `ψ`, the closed-immersion formula of weil-conjectures identifies
the Fourier transform of `P.punctual` with `P.kernelType ψ`. For `ψ ≠ 1`, apply the
transform with the same `ψ` to the inverse of the first isomorphism and then use inversion.
Commuting the reflection pullback with shifts cancels the three shifts. Commuting it with the
Tate twist identifies the transform of `P.kernelType ψ` with the reflection pullback of
`P.punctual` followed by the Tate twist of exponent `−1`.

The formulas are Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil* (1987), Théorème (1.4.2.1)(i), p. 149, with inversion (1.2.2.1),
p. 141, and the nontrivial character convention in (0.2), p. 134.
The registered source is `laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
