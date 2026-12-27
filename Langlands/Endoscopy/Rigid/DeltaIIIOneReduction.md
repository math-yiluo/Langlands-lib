# `Δ_III₁` at a stable conjugate through the rigid pairing

Module: `Langlands.Endoscopy.Rigid.DeltaIIIOneReduction`, namespace `Langlands.Endoscopy.Rigid`.

Let `F` be a nonarchimedean local field of characteristic `0` with separable closure `K`, and
`G` a group scheme over `F` with a central `z : Z → G`. Let `iS : S → G` be a maximal torus of
an object `[Z → S]` of Kaletha's category `𝒯`, `γ_T ∈ S(F)` with image `δ` in `G(K)`, and
`δ₀ ∈ G(F)` stably conjugate to `δ`. The factor `Δ_III₁(γ_H, δ₀) = ⟨inv(γ_H, δ₀), s_T⟩⁻¹` of
Langlands–Shelstad, *On the definition of transfer factors* (Math. Ann. 278, 1987), (3.4)
(source id `langlands-shelstad-1987-definition-transfer-factors`), computed with the torus `S`,
is then the inverse of the pairing `⟨inv(δ, δ₀), ṡ_S⟩`. Here `inv(δ, δ₀)` is the invariant in
`H¹(u → W, Z → S)` of the trivial rigid inner twist (§5.1) and `⟨-, -⟩` is the pairing of
Corollary 5.4 of T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`). This is the identity of Langlands–Shelstad
§3.4 that Kaletha uses in §5.3, in the proof of Proposition 5.6, with the Tate–Nakayama pairing
replaced by the rigid pairing.

## Injectivity along isomorphisms

`RigidH1.map_injective`: let `f : G → G'` be a bijective Galois-equivariant homomorphism
carrying `Z` into `Z'`. Then the map `RigidH1.map W f` from `H¹(u → W, Z → G)` to
`H¹(u → W, Z' → G')` is injective. Proof: if the images of two cocycles are cohomologous by
`a ∈ G'`, write `a = f(a')`. Injectivity of `f` shows that the two cocycles are cohomologous by
`a'`.

## The fixed character of `ṡ`

- `torusDualFixed X ṡ`: for `ṡ ∈ [Ŝ̄]⁺ = Hom(Ȳ_+, ℂ^×)` (`TorusDualPlus X`), the character
  `λ ↦ ṡ(q_* λ mod I Y)` of `X_*(S)`, as an `Aut(K/F)`-fixed point (`fixedDual`). It is fixed
  because `q_*(σ λ - λ)` lies in `I Y` (`latticeMap_mem_augmentationImage` of the module
  `Langlands.Endoscopy.Rigid.InflationPairing`).
- `torusDualFixed_apply`: its value at `λ` is `ṡ(q_* λ mod I Y)`.

## Centralizers

`centralizerLeTorus_of_surjective`: let `a = choiceWithTorus a₀ iS hiS`, let `δ` be the image of
`γ_T` in `G(K)`, and let `κ : S(K) → G(K)_δ` be a surjective homomorphism given on points by `iS`.
Then the centralizer of `γ_T` in `G(K)` lies in `S(K)` (`CentralizerLeTorus`). This is the
hypothesis of the uniqueness theorem `deltaIIIOneValueEq`, and of results that move
admissibility of choices to a `G(K)`-conjugate point.

## The reduction

`isDeltaIIIOneValue_stableConjugate`. The data:

- `inv` is the local invariant (`hinv`), and `ι` is a family with `IsKalethaTorusFamily inv W ι`;
- `XS = [Z → S]` is an object of `𝒯` with `XS.IsValid K`, `iS : S → G` is a maximal torus,
  `γ_T ∈ S(F)`, and `δ` is a rational point of `G(K)` equal to the image of `γ_T` (`hδK`, stated
  with `torusPoints` of `a = choiceWithTorus a₀ iS hiS`);
- `d` is a stable conjugate of `δ` for the trivial rigid inner twist `(id, 1)`, with point the
  image of `δ₀ ∈ G(F)` (`hδ₀`);
- `κ : S(K) → G(K)_δ` is Galois equivariant, carries `Z(K)` into `Z(K)`, is bijective, and is
  given on points by `iS`. These are the conditions on `κ` in `IsRigidFactorTerms`;
- `c ∈ H¹(u → W, Z → S)` maps to `inv(δ, δ₀) = invariant hz hsurj d` under `κ`;
- `ṡ ∈ [Ŝ̄]⁺` and `s_T : X_*(S_K) → ℂ^×` satisfy `ṡ(q_* λ mod I Y) = s_T(λ)` for every `λ`.
  For the refined endoscopic datum, this is the conclusion of
  `IsTransportedRefinement.apply_mk_latticeMap` (module
  `Langlands.Endoscopy.Rigid.TorusProjection`).

Conclusion: every `v` with `IsDeltaIIIOneValue F K a δ₀ γ_T s_T v` equals
`(torusPairing ι XS hXS c ṡ)⁻¹`.

Proof.

1. A value `v` comes with a class `inv(γ_H, δ₀) = [z_c] ∈ H¹(F, S_sc)`, where `S_sc` is the
   preimage of `S` in the simply connected cover. It also comes with `h ∈ G_sc(K)` such that
   `π(h) δ₀ π(h)⁻¹ = δ` and `z_c(σ) = h σ(h)⁻¹`, and with a fixed character `κ_sc` that is the
   restriction of `s_T` (`scRestriction`), such that the Tate–Nakayama value of `[z_c]` against
   `κ_sc` is `v⁻¹`.
2. Let `g` be the conjugating element of `d`, so `g δ g⁻¹ = δ₀`. Then `y = π(h) g` satisfies
   `y δ y⁻¹ = δ`, so `y` lies in the centralizer of `δ`.
3. Let `x ∈ H¹(F, S)` be the image of `[z_c]` under `S_sc → S` (`torusH1Map`). By
   `torusPoints_scToTorus`, the image in `G(K)` of its cocycle `σ ↦ z_c(σ)` is
   `σ ↦ π(h) σ(π(h))⁻¹`. Under `κ`, the inflation of `x` to `H¹(u → W, Z → S)` maps to the
   class of `w ↦ π(h) w(π(h))⁻¹` (`inflation_eq_mk`). With the trivial cocycle, `inv(δ, δ₀)` is
   the class of `w ↦ g⁻¹ w(g)` in the centralizer of `δ`, and
   `π(h) w(π(h))⁻¹ = y (g⁻¹ w(g)) w(y)⁻¹`. So the two classes agree. By `RigidH1.map_injective`,
   `c` is the inflation of `x`.
4. Let `b` be the Tate–Nakayama value of `x` against `torusDualFixed XS ṡ`
   (`existsUnique_hasTorusValue`). Then `⟨c, ṡ⟩ = b` by `torusPairing_schemeInflation`.
5. The character `torusDualFixed XS ṡ` pulls back along `S_sc → S` to `κ_sc`, since
   `ṡ(q_* λ) = s_T(λ)` and `scRestriction` is restriction along the same map. So the
   compatibility of the Tate–Nakayama pairing with morphisms of tori (`torusCupDescent`) gives
   `v⁻¹ = b`, that is, `v = ⟨c, ṡ⟩⁻¹`.

`deltaIIIOne_stableConjugate`: with the same data, if `Δ_III₁(γ_H, δ₀)` has a value, then
`deltaIIIOne F K a δ₀ γ_T s_T = ⟨c, ṡ⟩⁻¹` (`isDeltaIIIOneValue_deltaIIIOne`).
