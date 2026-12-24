# Conjugators for a change of Γ-splittings from a transport of pinnings

Module `Langlands.Endoscopy.TransferFactor.SplittingChangeTransport`. Its declarations are in the
namespace `Langlands.Endoscopy.TransferFactor`. The main result is
`isSplittingChangeConjugator_of_twistData`. It produces the conjugators
`IsSplittingChangeConjugator` of `Langlands.Endoscopy.TransferFactor.WeilSplittingChange` from a
transport of pinnings in the matrix model.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6, (2.6.1) and (2.6.2). There a change of the Γ-splitting of `ᴸG` is realized by an
element of `Ĝ`, and the embedding of `ᴸT` changes by the gauge-change cocycle `s_{p/p'}` (LS §2.4).
The part about the χ-data cochain uses Corollary 2.4.B in the exact form `gaugeSign_mul_mul` of
`Langlands.Endoscopy.TransferFactor.GaugeSignCoboundary`.

## Main theorem

`isSplittingChangeConjugator_of_twistData` has the following inputs:

* `hP : IsGaloisRootPairing ρX ρY P`: the pairing is invariant under `ρX`, `ρY`, and each `σ ∈ Γ`
  permutes the roots of `P` together with their coroots.
* `H : DualTits.TwistData grp P b ρY δ q j x s` and `H' : DualTits.TwistData grp P b' ρY δ q j' x' s`:
  twist data (`Langlands.Endoscopy.TransferFactor.DualTitsTwist`) for the old pinning `(b, j, x)` and
  the new pinning `(b', j', x')`, for the same section `s` and the same lift `δ : Γ →* P.Aut` of the
  Galois action.
* `htr : Cover.CanonicalEmbedding.IsPinningTransport grp P b b' j j' x x' g μ`: `(g, μ)` carries the
  old pinning to the new one.
* `hs : ∀ w, s w = g * s w * g⁻¹`: `g` commutes with the section.
* `χ`, the χ-data.

Its conclusion is `IsSplittingChangeConjugator grp P b b' ρX ρY q χ j j' x x' s h gc` with

    h = g · n(μ) · j(u),      gc(w) = gaugeSigns P b.IsPos (b.IsPos ∘ μ) (δ (q w)).

Here `n(μ) = DualTits.tits H.lifts μ` is the dual Tits representative of `μ` and
`u = negSigns P b.IsPos μ` is `∏ α(-1)` over the roots positive for `b` that `μ` makes negative.

## Proof

The four clauses of `IsSplittingChangeConjugator` are proved as follows.

1. `h` lies in `grp ∩ (GL_n × 1)`. Each of `g`, `n(μ)` and `j(u)` does, by `htr`,
   `DualTits.tits_mem` and the torus clause of the splitting.
2. `Int h ∘ j = j'`. `j(u)` commutes with `j(T̂)`, `Int n(μ) ∘ j = j ∘ μ̂` (`DualTits.tits_conj`), and
   `j' = Int g ∘ j ∘ μ̂` by `htr`.
3. The Tits elements. `DualTits.TwistData.eq_of_isGaloisWeylTwist` identifies every Tits element of
   the old data at `w` with `n(ω_w)` for the Weyl element `ω_w` of `H`. For the new data, take
   `n'(ω'_w)` from `H'`. The identity `h (n(ω_w) s(w)) h⁻¹ = j'(gc w) n'(ω'_w) s(w)` is
   `Cover.CanonicalEmbedding.twist_conj` at `z = 1`, with `s' = s`.
4. The χ-data cochain. Keep the same choices `Λ, S, v₀, v₁`. Let `p, p'` be the base gauges
   `basePositive P b`, `basePositive P b'` and `p₀ = choiceGauge q ρX Λ S`. By definition
   `r_p = s_{p/p₀} · O` and `r_{p'} = s_{p'/p₀} · O`, with `O` the product of the orbit cochains.
   `gaugeSigns_eq_gaugeSign` rewrites `gc(w)` as `s_{p/p'}(σ_w)`. For
   `t = ChiCochainCoboundary.gaugeTriple pair R p p' p₀`, `gaugeSign_mul_mul` gives
   `s_{p/p'} s_{p/p₀} s_{p'/p₀} = t (w t)⁻¹`. Since `s_{p/p₀}² = s_{p/p'}² = 1`
   (`gaugeSign_mul_self`), `r_p · gc · t (w t)⁻¹ = r_{p'}`.

## Auxiliary lemmas

* `T_mul_comm`, `T_mul_assoc`, `T_mul_left_comm`, `T_one_mul`: group identities in
  `T̂ = Multiplicative Y →* ℂˣ`, stated with the instances that the statements of the file
  elaborate to. The generic Mathlib lemmas do not rewrite there (compare
  `ChiCochainCoboundary.T_mul_inv`).
* `basePositive_root_iff_isPos`: `basePositive P b (P.root k) ↔ b.IsPos k`.
* `isPos_negIdx_iff`: `b.IsPos (negIdx P k) ↔ ¬ b.IsPos k`, for any finite reduced root pairing
  over `ℤ`. `Cover.CanonicalEmbedding.isPos_negIdx` proves the same for split pairings
  `SplitPairing F K T I`.
* `rho_root_eq_delta`: `ρX σ⁻¹ (P.root k) = P.root ((δ σ)⁻¹ k)`, from the clause `delta` of the twist
  data and the injectivity of the coroots.
* `gaugeSigns_eq_gaugeSign`: the product `gaugeSigns` over indices, for the positivity of `b` and its
  transport by `μ`, equals the gauge sign `s_{p/p'}(σ)` of LS §2.4 over roots, with `p, p'` the base
  gauges of `b, b'`. It uses `rho_root_eq_delta` and `basePositive_transport`.
* `gaugeSign_mul_self`: `s_{p₁/p₂}(σ)² = 1`.
