# The value of `Δ_III₁` is unique

Module `Langlands.Endoscopy.TransferFactor.InvariantUniqueness`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§3.4, definition (3.4) of `Δ_III₁` on p. 26.

## Setting

`F` is a nonarchimedean local field with separable closure `K`. `G` is a group scheme over `F`.
The choice `a` (`AlgebraicFundamentalGroup.Choice F G`) gives a maximal torus `i : T → G`, the
simply connected cover `G_sc` of the derived group, and the preimage `T_sc` of `T` in `G_sc`.
`γ_G ∈ G(F)` and `γ_T ∈ T(F)` are points, and `s_T ∈ T̂ = Hom(X_*(T_K), ℂ^×)`.

The module `Langlands.Endoscopy.TransferFactor.Invariant` defines:

* `IsInvariantClass F K a γG γT c`: `c ∈ H¹(F, T_sc)` is the class of a locally constant cocycle
  `z` with `z(σ) = h σ(h)⁻¹` in `G_sc(K)` for some `h ∈ G_sc(K)` with `h γ_G h⁻¹ = γ_T` in `G(K)`.
  This is `inv(γ_H, γ_G)` of LS (3.4).
* `IsDeltaIIIOneValue F K a γG γT sT v`: `v⁻¹` is the Tate–Nakayama pairing of such a class `c`
  with the restriction of `s_T` to `X_*(T_sc)`.
* `deltaIIIOne F K a γG γT sT`: a value chosen among those satisfying `IsDeltaIIIOneValue`, and `1`
  when there is none.

## Definition

`CentralizerLeTorus F K a γT`: every `g ∈ G(K)` that commutes with `i(γ_T)` lies in `i(T(K))`.
That is, the centralizer of `γ_T` in `G(K)` lies in `T(K)`.

LS assume that `γ_G` is strongly regular, so its centralizer is a maximal torus. Then `γ_T`, a
conjugate of `γ_G` that lies in `T`, has centralizer `T`. So `CentralizerLeTorus` is the form of
strong regularity that the definition of `inv(γ_H, γ_G)` uses. The predicate does not refer to
`γ_G`. The module does not derive it from `IsStronglyRegularPoint` of
`Langlands.Endoscopy.TransferFactor.RelativeStatements`.

## Statement

`DeltaIIIOneValueEqStatement`: for all `F`, `K`, `G`, `a`, `γ_G`, `γ_T`, `s_T` and `v : ℂˣ`, if
`CentralizerLeTorus F K a γT` holds and `IsDeltaIIIOneValue F K a γG γT sT v`, then
`deltaIIIOne F K a γG γT sT = v`.

As a consequence, `Δ_III₁` has at most one value: two values `v`, `v'` both equal `deltaIIIOne`.

## Provenance

In (3.4) LS call the class of `σ ↦ h σ(h)⁻¹` `inv(γ_H, γ_G)` and treat `Δ_III₁` as a single number,
which presumes that the class does not depend on `h`. The argument: if `h` and `h'` both
conjugate `γ_G` to `γ_T`, then the image of `h' h⁻¹` in `G(K)` commutes with `γ_T`. So it lies in
`T(K)`, and `h' h⁻¹` lies in `T_sc(K)`. The two cocycles then differ by the coboundary of
`h' h⁻¹`. Uniqueness of the Tate–Nakayama pairing value (`existsUnique_hasTorusValue`) gives
the rest. The statement makes this implicit step explicit; LS do not state it as a lemma.
