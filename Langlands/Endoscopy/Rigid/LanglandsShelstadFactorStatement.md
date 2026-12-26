# Statements: the normalized factor (5.1) for the Langlands–Shelstad factor

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3:
the definition (5.1) (printed p. 600), Proposition 5.6 and its proof (printed pp. 601–604). The
proof uses R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann.
278 (1987), §3.4 and Lemma 4.2.A. The notions are those of
`Langlands.Endoscopy.Rigid.TransferFactor` (the factor (5.1)),
`Langlands.Endoscopy.Rigid.RefinedDatum` (refined endoscopic data),
`Langlands.Endoscopy.TransferFactor.Relative` (the Langlands–Shelstad factor of a quasi-split
group) and `Langlands.Endoscopy.TransferFactor.InnerForm` (the relative factor of an inner form).
The file states the results and does not prove them.

**Scope.** Both `RigidFactorTrivialStatement` and `RigidFactorTransferStatement` are
vacuous. Their `TransferFactor.IsQuasiSplitTransferData` requires a correspondence on
all commutative group schemes, which fails already on $\mu_4$. See the
[scope discussion](../TransferFactor/WeilRelativeStatements.md#scope) and the
[relative identity with pinned Weil data](WeilTransferStatement.md).

## `RigidFactorTrivialStatement`

Let `F` be a `p`-adic field (a nonarchimedean local field of characteristic `0`) with separable
closure `K`, and let `inv` be the local invariant `Local.invariant F K` of the given valuation and
topology of `F`. This is the invariant through which the Tate–Nakayama pairing in `Δ_III₁`
(`HasTorusValue`, via `finiteInvariant`) is normalized. Let `W` be the canonical extension
(`UExtension.IsCanonical inv`) and `iotaT` a family with the properties of Kaletha's Theorem 4.8
(`IsKalethaTorusFamily`).

Let `G` be the group of `XG = [Z → G]`, `D` a standard endoscopic datum for the L-group `L`, and
`(H, 𝓗, ṡ, η)` a refined endoscopic datum for `[Z → G]` refining `D`
(`IsRefinedEndoscopicDatum`, with `ṡ = s ∈ Z(Ĥ̄)⁺`). Fix data for the Langlands–Shelstad factor
of the quasi-split group `G` (`IsQuasiSplitTransferData`) and a pair `(γ̄_H, γ̄_G)` that admits
admissible choices (`IsQuasiSplitChoice`). Let `Δ : H(F) → G(F) → ℂ` be a transfer factor
normalized at `(γ̄_H, γ̄_G)` (`IsTransferFactorAt`: `Δ(γ_H, γ_G) = Δ(γ̄_H, γ̄_G) Δ₀(γ_H, γ_G) /
Δ₀(γ̄_H, γ̄_G)` for all admissible choices, Langlands–Shelstad (3.7)).

Then `IsRigidStableFactor` holds for `Δ`: every value of (5.1) for the trivial rigid inner twist
`(id, 1)` at `(γ, δ₀)` (`IsRigidFactorValue` for `RigidInnerTwist.trivial`) is `Δ(γ, δ₀)`. That
is, for `δ ∈ G(F)` stably conjugate to `δ₀` and related to `γ`,

`Δ(γ, δ₀) = Δ(γ, δ) ⟨inv(δ, δ₀), ṡ_{γ,δ}⟩⁻¹`,

with the pairing of Corollary 5.4 (`torusPairing`). Kaletha states this identity, with the
Tate–Nakayama pairing, at the start of the proof of Proposition 5.6, citing Langlands–Shelstad
§3.4, and compares the two pairings by Theorem 4.8. Together with
`RigidFactorIndependenceStatement` it shows that (5.1) is well defined for the factor `Δ` of
Langlands–Shelstad, and for the trivial twist it returns `Δ`.

The hypothesis on `inv` fixes the invariant of the given valuation of `F`, rather than allowing
any `inv` with `IsLocalInvariant` (whose nonarchimedean case allows another valuative relation
and topology on `F`). It thus fixes a single normalization of the local invariant for both
pairings.

## Proof idea

1. A value of (5.1) at `(γ, δ₀)` comes with `δ ∈ G(F)`, related to `γ` through a maximal torus
   `S` of `G`, a maximal torus `S_H` of `H` and an admissible isomorphism `f : S_H → S`. It also
   comes with `g ∈ G(K)` such that `Ad(g) δ = δ₀`, and with `c ∈ H¹(u → W, Z → S)` mapping to
   `inv(δ, δ₀)`. For `z = 1` this is the image of the class of `σ ↦ g⁻¹ σ(g)` in `H¹(F, S)`.
2. Admissible choices (`IsQuasiSplitChoice`) exist for `(γ, δ)` on `S` with the embedding `f`:
   a-data and χ-data exist for every maximal torus (Langlands–Shelstad §§2.2, 2.5). The required
   values of `Δ_I`, `Δ_III₁` and `Δ_III₂` exist by local duality for tori. `Ad(g)` restricts to an
   `F`-isomorphism `S → S₀` onto the centralizer of `δ₀`, which transports these choices to
   choices for `(γ, δ₀)`.
3. By `IsTransferFactorAt`, `Δ(γ, δ) / Δ(γ, δ₀)` is the ratio of the two values of `Δ₀` (both
   sides vanish when `Δ(γ̄_H, γ̄_G) = 0`). The terms `Δ_I`, `Δ_II`, `Δ_III₂` and `Δ_IV` depend
   only on the transported torus data, so they agree. For `Δ_III₁`, if `h δ h⁻¹ = γ_T` then
   `(h g⁻¹) δ₀ (h g⁻¹)⁻¹ = γ_T`. The two invariant cocycles `σ ↦ h σ(h)⁻¹` therefore differ by
   the image under `Ad(h)` of `σ ↦ g⁻¹ σ(g)`. (`h` can be taken in the image of `G_sc(K)` up to
   `T(K)`, which does not change the classes in `H¹(F, T)`.) Since
   `Δ_III₁ = ⟨inv, s_T⟩⁻¹` (`IsDeltaIIIOneValue`), this gives
   `Δ(γ, δ₀) = Δ(γ, δ) ⟨inv(δ, δ₀), s_{γ,δ}⟩⁻¹`, where `s_{γ,δ} ∈ Ŝ^Γ` is the image of `D.s`.
4. Compare the pairings. `ṡ_{γ,δ} ∈ [Ŝ̄]⁺` (`IsTransportedRefinement`) maps to `s_{γ,δ}`:
   the field `image` of `IsRefinedEndoscopicDatum` identifies the image of `ṡ` with `D.s`, and
   `IsQuasiSplitChoice` requires `s_T` to map to `D.s`. Theorem 4.8 says the rigid pairing of
   the image of a class of `H¹(F, S)` with `ṡ_{γ,δ}` is its Tate–Nakayama pairing with
   `s_{γ,δ}`. This uses the naturality of `iotaT` along `[1 → S] → [Z → S]` and its
   Tate–Nakayama property for trivial `Z` (`IsKalethaTorusFamily`). The signs agree: the cup
   product convention of `HasTorusValue` is `ExponentialCupStatement`'s
   `⟨[a ∪ λ], κ⟩ = κ(λ)`, which matches `torusPairing`. Both use the invariant `inv`.

## `RigidFactorTransferStatement`

Same hypotheses on `F`, `inv`, `W`, `iotaT`, the refined endoscopic datum and `Δ` as above. Let
`(ψ, z) : G → G'` be a rigid inner twist realized by `Z` (`RigidInnerTwist`), and
`u : Γ → G_sc(K)` a cochain realizing the inner twist `ψ⁻¹ : G'_K → G_K` in the sense of
Langlands–Shelstad §3.4: `ψ⁻¹ σ(ψ⁻¹)⁻¹ = Int u(σ)` (`IsInnerTwistCochain` for the map
`(isoPoints t.iso).symm`). The twisting condition of `RigidInnerTwist` says
`ψ⁻¹ σ(ψ) = Int z(w)` for `w ↦ σ`, so this hypothesis says that `u(σ)` lifts the image of `z(w)`
in `G_ad(K)`. Such a `u` exists because `G_sc(K) → G_ad(K)` is surjective.

Then for `γ₁, γ₂ ∈ H(F)`, `δ'₁, δ'₂ ∈ G'(F)`, values `v₁, v₂` of (5.1) at `(γ₁, δ'₁)` and
`(γ₂, δ'₂)` (`IsRigidFactorValue`) and a value `r` of the relative factor
`Δ(γ₁, δ'₁; γ₂, δ'₂)` of Langlands–Shelstad (3.7) for the inner form `G'` and `ψ⁻¹`, `u`
(`IsInnerFormRelativeFactorValue`),

`v₁ = v₂ · r`.

That is, (5.1) is an absolute transfer factor for `G'`: this is the second assertion of
Kaletha's Proposition 5.6. With `RigidFactorTrivialStatement` and
`RigidFactorIndependenceStatement` it says that (5.1) is a well-defined absolute transfer factor
for every rigid inner twist. Its special case `γ₁ = γ₂` with `δ'₁`, `δ'₂` stably conjugate is the
transformation of (5.1) under stable conjugacy in `G'(F)`.

Proof idea (Kaletha, pp. 603–604): by Fact 5.5 (functoriality of the pairing of Corollary 5.4
for an enlargement `Z ⊆ Z'`), one may assume that `Z` contains the centre of the derived group
of `G`. Choose `δᵢ ∈ G(F)` stably conjugate to `δ'ᵢ`. By `IsTransferFactorAt`,
`Δ(γ₁, δ₁) / Δ(γ₂, δ₂)` is the relative factor of the quasi-split group, so it remains to show

`⟨inv(δ₁, δ'₁), ṡ_{γ₁,δ₁}⟩⁻¹ / ⟨inv(δ₂, δ'₂), ṡ_{γ₂,δ₂}⟩⁻¹
  = Δ(γ₁, δ'₁; γ₂, δ'₂) / Δ(γ₁, δ₁; γ₂, δ₂)`.

By Langlands–Shelstad Lemma 4.2.A the right side is the Tate–Nakayama pairing of
`inv(γ₁, δ'₁; γ₂, δ'₂) ∈ H¹(F, U)` with `s_U`, where `U = (S₁,sc × S₂,sc)/Z(G_sc)` and the class is
built from `u` and the conjugating elements (Langlands–Shelstad §3.4). Kaletha then forms
`V = (S₁ × S₂)/Z(G)` and the morphism `[Z × Z → S₁ × S₂] → [(Z × Z)/Z → V]` of `𝒯`. He compares
the image of `(inv(δ₁, δ'₁)⁻¹, inv(δ₂, δ'₂))` in `H¹(u → W, (Z × Z)/Z → V)` with the image of
`inv(γ₁, δ'₁; γ₂, δ'₂)` under `U → V`. The naturality and the Tate–Nakayama property of `iotaT`
(Theorem 4.8, `IsKalethaTorusFamily`) then give the equality (Kaletha's (5.4)).
