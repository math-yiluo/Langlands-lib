# Proof: the dictionary of twisted groups and twisted spaces

Module `Langlands.Stabilization.Conventions.TwistedGroupProof` proves
`Langlands.Stabilization.Conventions.TwistedGroupDictionary` as the theorem
`twistedGroupDictionary`. The statement is the conjunction of twelve translations between
Arthur, *The endoscopic classification of representations*, §3.1–§3.2, and
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.1–I.1.5;
the statement module `Langlands.Stabilization.Conventions.TwistedGroupStatement` and its
Markdown give the source locations. Each conjunct is proved separately, most of them through
the auxiliary lemmas below. The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Auxiliary lemmas

- `ad_eq_of`: if `δ g = φ(g) δ` for all `g` (with `B.right δ g` for `δ g` and `B.left` for
  left multiplication), then `ad_δ = φ`. Both sides are compared after applying the chart
  `B.chart δ : g ↦ gδ`, which is injective, using `TwistedSpace.right_eq_left_ad`.
- `ad_iso`: an isomorphism of twisted spaces `e` satisfies `ad_{e(p)} = ad_p`. Since `e`
  commutes with both actions, `e(p) g = e(p g) = e(ad_p(g) p) = ad_p(g) e(p)`, and `ad_eq_of`
  applies.
- `ofAut_ad`: in the model `TwistedSpace.ofAut θ` (`left x p = x p`, `right p x = p θ(x)`),
  `ad_g = Int(g) ∘ θ`, written `θ.trans (MulAut.conj g)`, by `ad_eq_of` and
  `g θ(h) = (g θ(h) g⁻¹) g`.
- `ofAutCongr` and `ofAutConj`: equal automorphisms give isomorphic models, and right
  multiplication by `c⁻¹` is an isomorphism `ofAut θ ≅ ofAut (Int(c) ∘ θ)`, because
  `p θ(g) c⁻¹ = (p c⁻¹)(c θ(g) c⁻¹)`.
- `arthur_ad`: on Arthur's component `G ⋊ θ`, the automorphism `ad` at `g ⋊ θ` is
  `Int(g) ∘ θ`. The coordinate isomorphism `arthurIso θ` from `G ⋊ θ` onto `ofAut θ` sends
  `g ⋊ θ` to `g`, so `ad_iso` and `ofAut_ad` give the value.
- `arthur_ad_point`: at the distinguished point `1 ⋊ θ = arthurMk θ 1`, `arthur_ad` gives
  `Int(1) ∘ θ = θ`.
- `mwToArthur`: the inverse of the chart isomorphism `chartIso B δ : ofAut (ad δ) ≅ B`,
  followed by the inverse of `arthurIso (ad δ)`, identifies `B` with Arthur's `G ⋊ ad_δ`.
  The chart sends `1` to `δ`, so the composite sends `δ` to `1 ⋊ ad_δ`.
- `arthurClassification`: an isomorphism `e : G ⋊ θ ≅ G ⋊ θ′` sends `1 ⋊ θ` to some point
  `c ⋊ θ′`. Then `Int(c) ∘ θ′ = ad_{c⋊θ′} = ad_{1⋊θ} = θ` by `arthur_ad`, `ad_iso` and
  `arthur_ad_point`, so `θ′ = Int(c⁻¹) ∘ θ`. Conversely, if `θ′ = Int(c) ∘ θ`, then
  `arthurIso θ`, `ofAutConj θ c` and the inverse of `arthurIso θ′` compose to an isomorphism.
- `innerTwist`: if `ad_δ = Int(c) = Int(c) ∘ id`, the inverse of the chart at `δ` and
  `ofAutCongr` identify `B` with `ofAut (Int(c) ∘ id)`, and the inverse of `ofAutConj id c`
  identifies that with `TwistedSpace.ordinary G`, which is `ofAut id`. Conversely, if
  `e : B ≅ ordinary G`, then for any point `δ` (one exists by `B.nonempty`),
  `ad_δ = ad_{e(δ)} = Int(e(δ))` by `ad_iso` and `ofAut_ad`.
- `transport_ad`: transporting a twisted space along `ψ : G ≃* H` conjugates `ad` by `ψ`:
  `ad_p` of the transport is `ψ ∘ ad_p ∘ ψ⁻¹`, by `ad_eq_of` and
  `TwistedSpace.right_eq_left_ad`.
- `arthurDual`: for a function `a` with values in the centre and `s ∈ Ĝ`, Arthur's condition
  `ArthurCentralizes L a s y`, that `s ⋊ ᴸθ_ω` centralizes `y`, is equivalent to
  `(s θ̂, 1) y (s θ̂, 1)⁻¹ = (a(w), 1) y`, where `θ̂ = L.twist`. Write `y = (m, w)` with
  `m` its matrix coordinate. The proof unfolds `arthurLTheta`: the first coordinate of
  `arthurLTheta L a y` is `a(w)⁻¹ (θ̂ m θ̂⁻¹)`, with the inverse factor on the left, and the
  second is `w`. It then compares both components. The only commutation it uses is that
  `s ∈ Ĝ` (`L.dual`) commutes with the central value `a(w)`, and hence with `a(w)⁻¹`, so that
  `s (a(w)⁻¹ (θ̂ m θ̂⁻¹)) s⁻¹ = a(w)⁻¹ ((s θ̂) m (s θ̂)⁻¹)`; no commutation of `s` with
  `θ̂ m θ̂⁻¹` is needed or available for an arbitrary pair `y`. Arthur's printed formula
  `ᴸθ_ω(g × w) = θ̂(g) a(w)⁻¹ × w` (§3.2, p. 130) is written for an element `g` of the abstract dual
  group; the matrix coordinate `m` of a lift over `w` can include the action of `w`, so that
  formula is not the unfolding used here, and putting the inverse factor on the right of
  `θ̂ m θ̂⁻¹` would in general change which `s` centralize `y`.

## The conjuncts

1. Arthur's division formulas (3.1.4) are computed componentwise in `G ⋊ ⟨θ⟩` by `simp`:
   the `G`-coordinates are `θ⁻¹(x₁⁻¹ x₂)` and `x₁ x₂⁻¹`, and the `⟨θ⟩`-coordinates are
   trivial.
2. `ad` at `g ⋊ θ` and at `1 ⋊ θ`: `arthur_ad` and `arthur_ad_point`.
3. Invariance of `ad` under isomorphisms: `ad_iso`.
4. Change of point: by left bijectivity, `δ′ = c δ` for some `c ∈ G`, and
   `TwistedSpace.ad_left` gives `ad_{cδ} = Int(c) ∘ ad_δ`.
5. Every twisted space with a point `δ` is isomorphic to `G ⋊ ad_δ`: `mwToArthur`.
6. Classification of Arthur's `G ⋊ θ`: `arthurClassification`.
7. Inner twists: `innerTwist`.
8. Quasi-split inner form: the first part is `transport_ad`. For the second, `transport_ad`
   and `arthur_ad_point` give `ad = ψ θ ψ⁻¹` at `1 ⋊ θ` in the transport of `G ⋊ θ`; the
   inverse of the chart at that point, `ofAutCongr`, `ofAutConj _ g` and the inverse of
   `arthurIso` compose to an isomorphism onto `H ⋊ θ*` with `θ* = Int(g) ∘ ψ θ ψ⁻¹`.
9. The trivial twist: `arthurIso` for `θ = id` sends `g ⋊ 1` to `g` by definition; `ad` at
   `1 ⋊ 1` is the identity by `arthur_ad_point`, and `ad` of `ordinary G = ofAut id` at `1` is
   `Int(1) ∘ id = id` by `ofAut_ad`.
10. The dual condition: the first part is `arthurDual`. For `g × 1` with `a(1) = 1`, the
    condition of `arthurDual` reduces on components to `s θ̂ g (s θ̂)⁻¹ = g`, that is,
    `s θ̂ g = g s θ̂`.
11. Endoscopic data: for a `Langlands.Endoscopy.Data.EndoscopicDatum` `D` with element
    `s̃ = D.s`, the field `D.s_mem` gives `s̃ θ̂⁻¹ ∈ Ĝ`. For `y` in `D.group`, `arthurDual`
    with the cocycle `D.cocycle` (centre-valued by `D.isCocycle`) and `s = s̃ θ̂⁻¹`, so that
    `s θ̂ = s̃`, turns Arthur's condition into the field `D.conj`.
12. Standard endoscopy (`θ = 1`, `a = 1`): after unfolding `ArthurCentralizes` and
    `arthurLTheta`, the trivial twist and the trivial cocycle cancel, and the condition
    `(s, 1) y (s, 1)⁻¹ = y` is rewritten as `(s, 1) y = y (s, 1)`.
