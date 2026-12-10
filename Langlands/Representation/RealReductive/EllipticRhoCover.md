# The ρ-cover of an elliptic Cartan subgroup

Module: `Langlands.Representation.RealReductive.EllipticRhoCover`.

Let `𝔥` be an elliptic Cartan subalgebra (`IsEllipticCartan`: θ-stable with `𝔥 ∩ 𝔭 = 𝔞_G`), `B`
its Cartan subgroup and `P`, `P'` positive systems of its roots. The ρ-cover of `B` for `P`
(`rhoCover`) consists of the pairs `(h, z) ∈ B × ℂˣ` with `z² = ξ_{2ρ_P}(h)`
(`rhoSquareCharacter`), and its Weyl denominator
is `Δ_P` (`weylDenominator`). This module proves three facts used to write character formulas
on the ρ-cover.

## Main results

- `IsEllipticCartan.isImaginaryCartanRoot`: every root of an elliptic Cartan subalgebra is
  imaginary. For `Y ∈ 𝔥`, `Y + Y†` lies in `𝔥 ∩ 𝔭 = 𝔞_G` (`IsEllipticCartan.inf_pSpace_eq`),
  on which roots vanish, while `α(Y†) = conj(α(Y))` (`daggerConjRoot_eq_neg`: the functional
  `Y ↦ −conj(α(Y†))` is `−α`). Hence `2 Re α(Y) = Re α(Y + Y†) = 0`.
- `card_sdiff_comm`: `#(P \ Q) = #(Q \ P)` for positive systems `P`, `Q`, since `α ↦ −α`
  exchanges the two sets.
- `IsEllipticCartan.imaginarySignature_eq`: `ε_I(P, P') = (−1)^{#(P' \ P)}`, because all roots
  are imaginary.
- `rhoCoverTransferMap` (with `rhoCoverTransfer_mem`): the map `(h, z) ↦ (h, z ξ_{ρ'−ρ}(h))`
  from the ρ-cover of `P` to that of `P'`, where `ρ = ρ_P`, `ρ' = ρ_{P'}`.
- `weylDenominator_rhoCoverTransferMap`: `Δ_{P'}(h, z ξ_{ρ'−ρ}(h)) = (−1)^{#(P' \ P)} Δ_P(h, z)`.
  For `α ∈ P' \ P` one has `−α ∈ P \ P'`, and `ξ_α (1 − ξ_α⁻¹) = ξ_α − 1 = −(1 − ξ_{−α}⁻¹)`
  since `ξ_{−α} = ξ_α⁻¹`.
- `rhoCoverCharacter` (with `rhoCoverCharacter_apply` and
  `isGenuineRhoCoverCharacter_rhoCoverCharacter`): for a character `ψ` of `B`, the map
  `(h, z) ↦ z ψ(h)` is a character of the ρ-cover; it is genuine when `ψ` is continuous.
