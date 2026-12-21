# Statements: the isogeny `Z(Ĝ̄)⁺ → Z(Ĝ)^Γ`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
printed pp. 598–599. The objects are those of `Langlands.Endoscopy.Rigid.RefinedCenter`, for an
arbitrary valid object `[Z → G]` of `𝓡` and a separable closure `K` of `F`; no hypothesis on `F`
is needed. The file states the results and does not prove them.

## `CenterImageStatement`

For every `ṡ ∈ Z(Ĝ̄)⁺`:

1. its image `centerImage ṡ ∈ Z(Ĝ)` is `Γ`-fixed. This is the defining property of `Z(Ĝ̄)⁺` as the
   preimage of `Z(Ĝ)^Γ`, checked on character modules: `ṡ` is trivial on
   `I π₁(G) ⊆ π₁(Ḡ)` and `q_* : π₁(G) → π₁(Ḡ)` is `Γ`-equivariant;
2. if `ṡ` lies in the identity component `Z(Ĝ̄)⁺∘`, then its image lies in `Z(Ĝ)^{Γ,∘}`. If
   `n m ∈ I π₁(G)` with `n ≠ 0`, then the image of `m` in `π₁(Ḡ)/I π₁(G)` is torsion, so `ṡ` is
   trivial on it.

So the isogeny induces a map `π₀(Z(Ĝ̄)⁺) → π₀(Z(Ĝ)^Γ)`. For `[Z → H]` this is the map through which
an isomorphism of refined endoscopic data induces an isomorphism of the underlying ordinary data.

## `CenterImageSurjectiveStatement`

Every `s ∈ Z(Ĝ)^Γ` is the image of some `ṡ ∈ Z(Ĝ̄)⁺`. Applied to `[Z → H]`, this is the assertion
of §5.3 that every endoscopic datum `(H, ℋ, s, η)` with `s ∈ Z(Ĥ)^Γ` comes from a refined
endoscopic datum `(H, ℋ, ṡ, η)`. On character modules: `π₁(G) → π₁(Ḡ)` is injective (both are
quotients of cocharacter lattices `X_*(T) ⊆ X_*(T̄)` by the same `X_*(T_sc)`), hence so is
`π₁(G)_Γ → π₁(Ḡ)/I π₁(G)`, and a character of `π₁(G)_Γ` extends because `ℂˣ` is divisible.
