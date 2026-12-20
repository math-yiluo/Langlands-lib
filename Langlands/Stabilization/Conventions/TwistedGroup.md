# Arthur's twisted groups as twisted spaces

Module `Langlands.Stabilization.Conventions.TwistedGroup`.

This module puts the twisted groups of Arthur and the twisted spaces of
Mœglin–Waldspurger into the one framework `Langlands.Endoscopy.TwistedSpace` (a set with
commuting simply transitive left and right actions of a group `G`, Mœglin–Waldspurger,
vol. 1, I.1.1, p. 3). It works with the groups of points: the algebraic structure, the field
of definition and the splittings are not part of these objects.

## Sources

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, AMS Colloquium Publications 61, 2013 (`arthur-2013-endoscopic-classification`).
  §3.1, p. 125: a twisted group is a triplet `G = (G⁰, θ, ω)` with `θ` a semisimple
  `F`-automorphism of `G⁰`, realized as the component `G = G⁰ ⋊ θ` of `G⁰ ⋊ ⟨θ⟩`, a
  `G⁰`-bitorsor with distinguished point `θ = 1 ⋊ θ`; formula (3.1.4) gives
  `y₁⁻¹ y₂ = θ⁻¹(x₁⁻¹ x₂)` and `y₁ y₂⁻¹ = x₁ x₂⁻¹` for `y_i = x_i ⋊ θ`. §3.2, p. 130: the
  L-automorphism `ᴸθ = ᴸθ_ω : g × w ↦ θ̂(g) a_ω(w)⁻¹ × w` of `ᴸG⁰`, where `a_ω` is a
  1-cocycle of `W_F` in `Z(Ĝ⁰)` Langlands dual to `ω`, and the dual bitorsor
  `Ĝ = Ĝ_ω = Ĝ⁰ ⋊ ᴸθ_ω`.
- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
  Progress in Mathematics 316, 2016 (`moeglin-waldspurger-2016-twisted-stabilization-1`).
  I.1.1, p. 3: twisted space `G̃`, `γ g = ad_γ(g) γ`.

## Definitions

- `TwistedSpaceIso B C`: a bijection `X ≃ Y` between twisted spaces over the same group `G`
  with `e(g p) = g e(p)` and `e(p g) = e(p) g`. `refl`, `symm`, `trans` are the identity,
  inverse and composite.
- `chartIso B δ`: the left chart `g ↦ g δ` (`TwistedSpace.chart`) as an isomorphism from
  `TwistedSpace.ofAut (B.ad δ)` (the model `G` with `g · p = g p`, `p · g = p (ad δ)(g)`)
  onto `B`. It is the identity `δ g = ad_δ(g) δ` of Mœglin–Waldspurger I.1.1, p. 3.
- `transport ψ B`: for a group isomorphism `ψ : G ≃* H`, the same set with `h ∈ H` acting on
  both sides by `ψ⁻¹(h)`. It is used for the passage to a quasi-split inner form.
- `arthurCyclic θ = ⟨θ⟩ ⊆ Aut(G)` (`Subgroup.zpowers θ`), and `ArthurGroup θ`: the semidirect
  product `G ⋊ ⟨θ⟩` for the tautological action. Its product is
  `(g₁, σ₁)(g₂, σ₂) = (g₁ σ₁(g₂), σ₁ σ₂)`.
- `arthurGenerator θ`: `θ ∈ ⟨θ⟩`. `ArthurComponent θ`: the elements of `G ⋊ ⟨θ⟩` whose second
  coordinate is `θ`, that is Arthur's `G ⋊ θ`. `arthurMk θ g = g ⋊ θ`, `arthurPoint θ = 1 ⋊ θ`
  (Arthur's distinguished point `θ`), `arthurCoord θ : (g ⋊ θ) ↦ g`.
- `arthurTwistedGroup θ`: the twisted space structure on `G ⋊ θ` given by multiplication in
  `G ⋊ ⟨θ⟩`: `x · (g ⋊ θ) = (x g) ⋊ θ` and `(g ⋊ θ) · x = (g θ(x)) ⋊ θ`. The lemmas
  `arthurCoord_left` and `arthurCoord_right` record these two formulas in coordinates.
- `arthurIso θ`: the coordinate map as an isomorphism `G ⋊ θ ≅ TwistedSpace.ofAut θ`.
- `arthurLTheta L a y`: Arthur's `ᴸθ_ω` in the matrix model
  `Langlands.Endoscopy.Data.TwistedMatrixLGroup` of `ᴸG = Ĝ ⋊ W`, where `θ̂` is conjugation by
  the matrix `(twist, 1)`. For `y = g × w` it is `(a(w)⁻¹, 1) · (twist, 1) y (twist, 1)⁻¹`,
  that is `θ̂(g) a(w)⁻¹ × w` (the central element `a(w)⁻¹` of `Ĝ` commutes with `θ̂(g)`).
- `ArthurCentralizes L a s y`: Arthur's element `s ⋊ ᴸθ_ω` of the dual bitorsor
  `Ĝ⁰ ⋊ ᴸθ_ω`, written by its coordinate `s`, centralizes `y`:
  `(s, 1) · ᴸθ_ω(y) · (s, 1)⁻¹ = y`.

## Normalizations

Arthur's group `G⁰ ⋊ ⟨θ⟩` is formed with the subgroup `⟨θ⟩` of `Aut(G⁰)`; only its
component over `θ` enters the twisted trace formula, and the formulas (3.1.4) are identities
in this group. Arthur requires `θ` to be semisimple and later (§3.2, p. 130) replaces `G⁰` by a
quasi-split inner form `G*` with `θ* = Int(g_θ) ψ θ ψ⁻¹` preserving an `F`-splitting; these
conditions concern the algebraic group and its field of definition and are not imposed on the
groups of points here. The character `ω` enters the endoscopic data only through the cocycle
`a_ω`, which is the argument `a` of `arthurLTheta`.
