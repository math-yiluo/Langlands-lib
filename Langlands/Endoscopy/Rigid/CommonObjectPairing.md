# Two torus pairings differing by a Tate–Nakayama value

Module `Langlands.Endoscopy.Rigid.CommonObjectPairing`.

## Source and purpose

In the proof of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 5.6, the pairings `⟨inv(δᵢ, δ'ᵢ), ṡᵢ⟩` at two points are compared in one object of
Kaletha's category `𝒯`: there the two classes differ by a class inflated from `H¹(F, S')`, whose
pairing is a Tate–Nakayama value. This module states that comparison for rigid cocycles. It is a
derived lemma, not a numbered statement of the source.

## Setting and notation

- `F` is a non-archimedean local field of characteristic zero, `K` a separable closure, `W` an
  extension `u → W → Γ` of Kaletha with a torus family `iotaT` satisfying
  `IsKalethaTorusFamily inv W iotaT`, where `inv` is the local invariant.
- `(fᵢ, f̄ᵢ, gᵢ) : Xᵢ → X'` (`i = 1, 2`) are morphisms of `𝒯` between valid objects:
  `z_{Xᵢ} ≫ fᵢ = gᵢ ≫ z_{X'}` and `qᵢ ≫ f̄ᵢ = fᵢ ≫ q'`; `ṡ₁`, `ṡ₂`, `ṡ'` are dual elements
  (`TorusDualPlus`) with `ṡᵢ = ṡ' ∘ (f̄ᵢ)_*` on `Ȳ_+`.
- `torusPairing iotaT X hX` is the pairing `⟨·, ·⟩` of `H¹(u → W, Z → S)` with `[Ŝ̄]⁺`, and
  `HasTorusValue F K S κ y v` says that the Tate–Nakayama pairing of `y ∈ H¹(F, S)` with an
  `Aut(K/F)`-fixed `κ ∈ Ŝ` is `v`. `lcClass e he` is the class of a locally constant cocycle `e`.

## Contents

- `torusPairing_eq_mul_of_cocycle_comparison`: let `C₁`, `C₂` be rigid cocycles of `X₁`, `X₂`,
  `e` a locally constant Galois cocycle of `S'` and `t ∈ S'(K)` with
  `f₂(C₂(w)) = t⁻¹ f₁(C₁(w)) e(σ_w) σ_w(t)` for every `w ∈ W` (`σ_w` the image of `w` in `Γ`).
  If `κ ∈ \hat{S'}` is fixed with `κ(λ) = ṡ'(q'_* λ)` and `v` is the Tate–Nakayama value of `[e]`
  at `κ`, then `⟨[C₂], ṡ₂⟩ = ⟨[C₁], ṡ₁⟩ v`.

## Proof

By `schemeMap_mk_eq_mul_schemeInflation` (module `Langlands.Endoscopy.Rigid.QuotientTorusPairing`)
the image of `[C₂]` in `H¹(u → W, Z' → S')` is the image of `[C₁]` times the inflation of `[e]`.
`torusPairing_eq_mul_of_schemeMap_eq` (same module) turns this into
`⟨[C₂], ṡ₂⟩ = ⟨[C₁], ṡ₁⟩ ⟨infl [e], ṡ'⟩`, and `torusPairing_schemeInflation` (module
`Langlands.Endoscopy.Rigid.InflationPairing`) identifies `⟨infl [e], ṡ'⟩` with the Tate–Nakayama
value `v`.
