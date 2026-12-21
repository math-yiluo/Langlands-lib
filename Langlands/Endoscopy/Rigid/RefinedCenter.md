# The isogeny `Z(Ĝ̄)⁺ → Z(Ĝ)^Γ` behind refined endoscopic data

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
printed pp. 598–599: the passage from an endoscopic datum `(H, ℋ, s, η)` with `s ∈ Z(Ĥ)^Γ` to a
refined one `(H, ℋ, ṡ, η)` with `ṡ ∈ Z(Ĥ̄)⁺`, `H̄ = H/Z`, and the comparison of `π₀(Z(Ĥ̄)⁺)` with
`π₀(Z(Ĥ)^Γ)` used for isomorphisms of refined data. The file contains the group-side part of this,
for an arbitrary object `[Z → G]` of `𝓡` (`ReductiveObject`, from
`Langlands.Endoscopy.Rigid.Abelianized`); applied to `[Z → H]` it gives the objects of §5.3. The
statements are in `Langlands.Endoscopy.Rigid.RefinedCenterStatement`.

## Centres of dual groups through `π₁`

As in `Langlands.Endoscopy.Rigid.Pairing`, the centres of the complex dual groups are described by
their character modules, the algebraic fundamental groups of `Langlands.GroupScheme.AlgebraicFundamentalGroup`:
`X^*(Z(Ĝ)) = X^*(T̂)/ℤΦ̂ = X_*(T)/X_*(T_sc) = π₁(G)` for a maximal torus `T`.

- `ReductiveCenterDual hX` is `Z(Ĝ)`, as the group of complex characters of `π₁(G)`.
- `IsGaloisFixedCenter s` says that `s ∈ Z(Ĝ)^Γ`: the character is invariant under the Galois
  action on `π₁(G)`, i.e. it is a character of `π₁(G)_Γ`.
- `augmentationRed hX` is `I π₁(G) ⊆ π₁(G)`, spanned by the `σ m − m`, so `π₁(G)_Γ` is the
  quotient by it.
- `IsInFixedIdentityComponent s` says that `s ∈ Z(Ĝ)^{Γ,∘}`: `s` is `Γ`-fixed and trivial on the
  torsion of `π₁(G)_Γ` (the elements `m` with `n m ∈ I π₁(G)` for some `n ≠ 0`). The identity
  component of a diagonalizable group with character module `A` has character module `A/A_tors`.

## The isogeny and components

`Z(Ĝ̄)⁺` (`ReductiveDualPlus` in `Langlands.Endoscopy.Rigid.Pairing`) is the preimage of `Z(Ĝ)^Γ`
under the isogeny `Z(Ĝ̄) → Z(Ĝ)` dual to `q : G → Ḡ`; it is the group of characters of
`π₁(Ḡ)/I π₁(G)`.

- `toYbarPlusRed hX : π₁(G) → π₁(Ḡ)/I π₁(G)` is `q_*` (`fundamentalGroupMap`) followed by the
  quotient map.
- `centerImage ṡ` is the image `s ∈ Z(Ĝ)` of `ṡ ∈ Z(Ĝ̄)⁺`: the restriction of the character `ṡ`
  along `toYbarPlusRed`. On character modules the isogeny `Z(Ĝ̄) → Z(Ĝ)` is `q_* : π₁(G) → π₁(Ḡ)`,
  which is why the image is a restriction of characters.
- `SameComponent ṡ ṡ'` says that `ṡ` and `ṡ'` have the same image in `π₀(Z(Ĝ̄)⁺)`, i.e. that
  `ṡ ṡ'⁻¹` lies in the identity component (`IsInIdentityComponent`).

In §5.3 an isomorphism of refined endoscopic data must carry `ṡ` to an element with the same image
in `π₀(Z(Ĥ̄')⁺)`, whereas an isomorphism of ordinary data only compares the images in a quotient of
`π₀(Z(Ĥ')^Γ)`. The source remarks that `π₀(Z(Ĥ̄)⁺) → π₀(Z(Ĥ)^Γ)` is surjective with finite
kernel, so that an ordinary datum has only finitely many refinements up to isomorphism; finiteness
also follows from `π₀(Z(Ĝ̄)⁺)` being dual to the torsion of the finitely generated module
`π₁(Ḡ)/I π₁(G)`. This file does not state these remarks; `RefinedCenterStatement` states the
well-definedness of the map on `π₀` and the surjectivity of `Z(Ĝ̄)⁺ → Z(Ĝ)^Γ`.
