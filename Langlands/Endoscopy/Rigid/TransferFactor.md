# Normalized transfer factors for rigid inner twists

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
printed pp. 599–600, formula (5.1), and §5.4, printed p. 608, formula (5.10).

Let `G` be quasi-split over `F`, `Z ⊆ G` a finite central subgroup and `(ψ, z) : G → G'` a rigid
inner twist realized by `Z` (`RigidInnerTwist`). Kaletha starts from an absolute transfer factor
`Δ` for an endoscopic group `H` of `G` and defines, for related `γ ∈ H(F)` and strongly regular
`δ' ∈ G'(F)`,

  `Δ[ψ, z](γ, δ') = Δ(γ, δ) · ⟨inv(δ, δ'), ṡ_{γ,δ}⟩⁻¹`      (5.1)

where `δ ∈ G(F)` is stably conjugate to `δ'` and `ṡ_{γ,δ}` is the image of the refined element
`ṡ ∈ Z(Ĥ̄)⁺` for the torus `S` centralizing `δ`. In this file `Δ` is an arbitrary function
`H(F) × G(F) → ℂ` (any normalization of the absolute factor may be inserted), and `H` is the group
`XH.G` of a second object `[Z → H]` of Kaletha's category `𝓡` (`ReductiveObject`); the
`z`-pair of Kaletha's text is not modelled, i.e. `𝓗` is treated as an L-group of `H`, as in
`Langlands.Endoscopy.TransferFactor.Relative`. `K` is a separable closure of `F`.

## `IsTorusProjection`

For a maximal torus `j : T → H`, `p : X_*(T_K) → π₁(H)` is the canonical projection: some
`g ∈ H(K)` conjugates `j(T_K)` onto the torus of the chosen presentation of `π₁(H)` through an
isomorphism `e : T_K ≅ T₀,K` (with `j ≫ Ad(g) = e ≫ (inclusion)`), and `p ν` is the class of
`ν ≫ e`. The class does not depend on `g`, since the Weyl group acts trivially on `π₁(H)`.

## `IsTransportedRefinement`

For a torus object `[Z → S]` and a maximal torus `j̄ : S̄ → H̄`, `ṡ_S ∈ [Ŝ̄]⁺` is the image of
`ṡ` under the map `Z(Ĥ̄)⁺ → [Ŝ̄]⁺` dual to `j̄` (Kaletha p. 600): on the class of `ν ∈ X_*(S̄)`,
`ṡ_S` takes the value of `ṡ` on the class of `p ν` in `π₁(H̄)/I π₁(H)`, where `p` satisfies
`IsTorusProjection` for `j̄`.

## `IsRigidFactorTerms`

`IsRigidFactorTerms … t Δ γ δ' a b` says that `a = Δ(γ, δ)` and `b = ⟨inv(δ, δ'), ṡ_{γ,δ}⟩`
for a choice of the following data:

* `δ ∈ G(F)`, with its image `δ_K ∈ G(K)` as a rational point, and an element `d` of
  `𝒞_Z(δ)` (`StableConjugate`) whose point is the image of `δ' ∈ G'(F)`;
* an object `X_S = [Z_S → S]` of `𝒯` with an isomorphism `ζ_S : Z_S ≅ Z`, a maximal torus
  `i_S : S → G` with `z_S ≫ i_S = ζ_S ≫ z`, a maximal torus `i_H : S_H → H` and an isomorphism
  `f : S_H → S` that is admissible (`IsAdmissibleEmbedding`, Kaletha p. 600), together with
  `δ_H ∈ S_H(F)` such that `i_H(δ_H) = γ` and `i_S(f(δ_H)) = δ`;
* `κ : S(K) → G(K)_δ`, equal to `i_S` on `K`-points, Galois-equivariant, sending `Z_S(K)` into
  `Z(K)`, and bijective onto the centralizer of `δ_K` (so `S` is the centralizer of `δ` and `δ` is
  strongly regular);
* `c ∈ H¹(u → W, Z_S → S)` with `κ_*(c) = inv(δ, δ')` (`invariant`, Kaletha §5.1);
* `j̄ : S̄ → H̄` with `f ≫ q_S ≫ j̄ = i_H ≫ q_H`, the maximal torus of `H̄ = H/Z` induced by `f`,
  and `ṡ_S` the transported refinement for `j̄`;
* `b = ⟨c, ṡ_S⟩` (`torusPairing` for the family `iotaT`, Kaletha Corollary 5.4 for tori).

## `IsRigidFactorValue` and `IsRigidFactorValue'`

`IsRigidFactorValue … v` says `v = a · b⁻¹` for some terms `(a, b)`, which is (5.1).
`IsRigidFactorValue' … v` says `v = a · b`, which is (5.10): Kaletha uses it in §5.4 for factors
`Δ'` of the other convention of Kottwitz–Shelstad, such as the Whittaker normalization, where "we
must add an inverse to (5.1)". The definitions record every value obtained from some choice; that
the value does not depend on the choice is Proposition 5.6
(`RigidFactorIndependenceStatement` of `Langlands.Endoscopy.Rigid.TransferFactorStatement`).

## `IsRigidStableFactor`

`IsRigidStableFactor … Δ` says that every value of (5.1) for the trivial rigid inner twist
`(id, 1) : G → G` (`RigidInnerTwist.trivial`) at `(γ, δ₀)`, `δ₀ ∈ G(F)`, equals `Δ(γ, δ₀)`.
Unfolded, `Δ(γ, δ₀) = Δ(γ, δ) · ⟨inv(δ, δ₀), ṡ_{γ,δ}⟩⁻¹` for stably conjugate `δ, δ₀ ∈ G(F)`,
where `inv(δ, δ₀)` is the inflation of the usual class in `H¹(F, S)`. This is the identity of
Langlands–Shelstad (1987), §3.4, that Kaletha quotes in the proof of Proposition 5.6, with the
Tate–Nakayama pairing written as the pairing of Corollary 5.4 by Theorem 4.8. It says that the
normalization (5.1) applied to the trivial twist returns `Δ`.
