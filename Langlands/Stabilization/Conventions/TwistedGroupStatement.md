# Statements: Arthur's twisted groups and Mœglin–Waldspurger's twisted spaces

Module `Langlands.Stabilization.Conventions.TwistedGroupStatement`, over the definitions of
`Langlands.Stabilization.Conventions.TwistedGroup`. This file states the dictionary and
does not prove it. The entry statement `TwistedGroupDictionary` is the conjunction of the
twelve statements below.

Sources: Arthur, *The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §3.1, p. 125, and §3.2, pp. 130–131;
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, 2016
(`moeglin-waldspurger-2016-twisted-stabilization-1`), I.1.1, p. 3, I.1.2, pp. 3–5, and
I.1.5, pp. 8–9; Kottwitz–Shelstad, *Foundations of twisted endoscopy*, 1999
(`kottwitz-shelstad-1999-foundations-twisted-endoscopy`), §2.1, p. 17, condition (2.1.4a)
`Int(s) ∘ ᴸθ ∘ ξ = a′ · ξ`.

## Groups and twisted spaces

- `ArthurDivisionStatement`: Arthur (3.1.4), p. 125. For `y₁ = x₁ ⋊ θ`, `y₂ = x₂ ⋊ θ` in
  `G ⋊ ⟨θ⟩`: `y₁⁻¹ y₂ = θ⁻¹(x₁⁻¹ x₂)` and `y₁ y₂⁻¹ = x₁ x₂⁻¹`, as elements of `G ⊆ G ⋊ ⟨θ⟩`.
- `ArthurAdStatement`: the automorphism `ad` of Mœglin–Waldspurger I.1.1 (`δ g = ad_δ(g) δ`)
  at Arthur's point `g ⋊ θ` is `x ↦ g θ(x) g⁻¹`; at the distinguished point `1 ⋊ θ` it is
  Arthur's `θ`.
- `IsoAdStatement`: an isomorphism `e` of twisted spaces satisfies `ad_{e(p)} = ad_p`.
- `AdChangeStatement`: Mœglin–Waldspurger I.1.1, p. 3, `ad_{gγg′} = ad_g ∘ ad_γ ∘ ad_{g′}`;
  hence for two points `δ, δ′` there is `c` with `ad_{δ′} = Int(c) ∘ ad_δ`.
- `MWToArthurStatement`: a twisted space `G̃` with a point `δ` is isomorphic to Arthur's
  `G ⋊ θ` for `θ = ad_δ`, by an isomorphism sending `δ` to `1 ⋊ θ`.
- `ArthurClassificationStatement`: `G ⋊ θ ≅ G ⋊ θ′` if and only if `θ′ = Int(c) ∘ θ` for some
  `c ∈ G`.

Together these say that Arthur's twisted groups (a group with an automorphism, the twisted
space with a distinguished point) and Mœglin–Waldspurger's twisted spaces (with some point)
determine each other: `G̃ ↦ (G, ad_δ)` and `θ ↦ G ⋊ θ` are inverse up to isomorphism, and
the class of `θ` modulo inner automorphisms is the isomorphism invariant.

- `InnerTwistStatement`: Mœglin–Waldspurger I.1.1, p. 3: `G̃` is "à torsion intérieure"
  (some `ad_γ` is inner) exactly when `G̃` is isomorphic to `G` acting on itself by left and
  right multiplication (`TwistedSpace.ordinary G`).
- `ArthurInnerFormStatement`: for a group isomorphism `ψ : G ≃* H` (an inner twisting
  `ψ : G⁰ → G*`, Arthur p. 130; Mœglin–Waldspurger I.1.2), the transported space has
  `ad_p = ψ ∘ ad_p ∘ ψ⁻¹`, and the transport of `G ⋊ θ` is isomorphic to `H ⋊ θ*` for
  Arthur's normalization `θ* = Int(g) ∘ ψ θ ψ⁻¹`, for every `g ∈ H`.
- `TrivialTwistStatement`: for `θ = 1`, `arthurIso` identifies `G ⋊ 1` with
  `TwistedSpace.ordinary G`, sending `g ⋊ 1` to `g`, and `ad = 1` at `1 ⋊ 1` and at `1`.

## The cocycle and the dual bitorsor

Arthur's endoscopic datum has a semisimple element `s′` of the dual bitorsor
`Ĝ = Ĝ⁰ ⋊ ᴸθ_ω`, where `ᴸθ_ω(g × w) = θ̂(g) a_ω(w)⁻¹ × w` (p. 130), subject to the conditions
(2.1.1)–(2.1.4) of Kottwitz–Shelstad (Arthur, p. 130). Condition (2.1.4a) reads
`Int(s) ∘ ᴸθ ∘ ξ = a′ · ξ` for a cocycle `a′` in the class of `a`; with `ᴸθ_ω` formed with
`a′`, it says that `s′ = s ⋊ ᴸθ_ω` centralizes `ξ(𝒢′)`.
Mœglin–Waldspurger's datum `(G′, 𝒢′, s̃)` has `s̃ ∈ Ĝ θ̂` with
`ad_{s̃}(g, w) = (a(w) g, w)` on `𝒢′` (I.1.5, p. 9); this is the structure
`Langlands.Endoscopy.Data.EndoscopicDatum`, with `s̃ = D.s` and the cocycle `D.cocycle`.
The cocycle enters with opposite exponents in the two conventions.

- `ArthurDualStatement`: for a function `a` with values in `Z(Ĝ)` and `s ∈ Ĝ`, Arthur's
  `s ⋊ ᴸθ_ω` centralizes `y = g × w` if and only if `s̃ = s θ̂` satisfies
  `s̃ y s̃⁻¹ = (a(w), 1) y`; when `a(1) = 1`, on `Ĝ` both conditions say that `g` commutes
  with `s̃`, so the connected centralizers of (2.1.4b) and of I.1.5 agree.
- `ArthurDatumStatement`: for every `D : EndoscopicDatum L a`, the element `s = s̃ θ̂⁻¹` lies in
  `Ĝ`, and `s ⋊ ᴸθ_ω` (formed with the cocycle `D.cocycle`) centralizes `𝒢′`.
- `ArthurDualStandardStatement`: for standard endoscopy (`θ̂ = 1`, `a = 1`,
  `MatrixLGroup.untwisted`), Arthur's condition is that `(s, 1)` commutes with `y`.

The correspondence `ω ↔ a` between the character `ω` of `G⁰(𝔸)/G⁰(F)` (resp. of `G(F)`
locally) and the class of `a` in `H¹(W_F, Z(Ĝ))` is Langlands' correspondence in both sources
(Arthur p. 130; Mœglin–Waldspurger I.1.5, pp. 8–9) and is the same in both.
