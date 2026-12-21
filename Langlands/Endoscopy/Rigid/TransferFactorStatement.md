# Statements: Proposition 5.6 for the normalized factor (5.1)

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
Proposition 5.6 and its proof, printed pp. 601–602. The notions are those of
`Langlands.Endoscopy.Rigid.TransferFactor`. The file states the results and does not prove them.

## `RigidFactorIndependenceStatement`

Let `F` be a field of characteristic `0` with separable closure `K` and local invariant `inv`
(`IsLocalInvariant`), `W` the canonical extension (`UExtension.IsCanonical`) and `iotaT` a family
with the properties of Kaletha's Theorem 4.8 (`IsKalethaTorusFamily`). Let `Δ` satisfy
`IsRigidStableFactor`. Then for every rigid inner twist `(ψ, z) : G → G'` realized by `Z`, every
`γ ∈ H(F)` and `δ' ∈ G'(F)`, any two values `v, v'` of (5.1) at `(γ, δ')`
(`IsRigidFactorValue`) are equal. This is the first assertion of Proposition 5.6 (the value does
not depend on the choice of `δ`), together with the independence of the other auxiliary data
(tori, the isomorphism `ζ_S`, the admissible isomorphism, `j̄`), which Kaletha leaves implicit.

Proof idea (Kaletha, pp. 601–602): for two choices with points `δ, δ₀` both stably conjugate to
`δ'`, `δ = Ad(g₀) δ₀` for some `g₀ ∈ G(K)`. `IsRigidStableFactor`, applied to terms for the trivial
twist built from the data of `δ₀` and the class `inv(δ₀, δ)`, gives
`Δ(γ, δ) = Δ(γ, δ₀) ⟨inv(δ₀, δ), ṡ_{γ,δ₀}⟩⁻¹`. Transport `inv(δ, δ')` and `ṡ_{γ,δ}` to `S₀`
by `Ad(g₀) : S₀ → S` (naturality of `iotaT`; the admissible isomorphism carrying `γ` to `δ` is
unique, so it is `Ad(g₀)` after the one carrying `γ` to `δ₀`, and `ṡ_{γ,δ}` transports to
`ṡ_{γ,δ₀}`). The cocycle `w ↦ g₀⁻¹ g⁻¹ z(w) w(g) w(g₀)` representing the transported
`inv(δ, δ')` times `g₀⁻¹ w(g₀)` represents `inv(δ₀, δ')`, so additivity of `iotaT` gives
`⟨inv(δ₀, δ), ṡ_{γ,δ₀}⟩ ⟨inv(δ, δ'), ṡ_{γ,δ}⟩ = ⟨inv(δ₀, δ'), ṡ_{γ,δ₀}⟩`. Different choices of
the tori and isomorphisms for the same `δ` are compared in the same way with `g₀ = 1`.

## `RigidFactorInvarianceStatement`

With no hypothesis on `Δ`: a value of (5.1) at `(γ, δ')` is also a value at `(γ, x δ' x⁻¹)` for
`x ∈ G'(F)`; and for an isomorphism `(f, g) : (ψ₁, z₁) → (ψ₂, z₂)` of rigid inner twists
(`RigidInnerTwist.Iso`), a value for `(ψ₁, z₁)` at `(γ, δ')` is a value for `(ψ₂, z₂)` at
`(γ, f(δ'))`. This is the invariance of Proposition 5.6 under isomorphisms of rigid inner twists
("inv(δ, δ') depends only on the isomorphism class of δ' in 𝒞_Z(δ)"), and invariance under
rational conjugacy in `G'`.

Proof idea: keep all data of the given terms and change only the element of `𝒞_Z(δ)`. For `x`,
replace the conjugating element `g` by `ψ⁻¹(x) g`; rationality of `x` in `G'` and the twisting
condition of `(ψ, z)` give `w(ψ⁻¹(x)) = z(w)⁻¹ ψ⁻¹(x) z(w)`, so the cocycle `w ↦ g⁻¹ z(w) w(g)`
is unchanged. For `(f, g₁)`, replace `g` by `g₁ g`; the relation `z₂(w) = g₁ z₁(w) w(g₁)⁻¹`
again leaves the cocycle unchanged. In both cases the new conjugating element is fixed by an open
subgroup of `Γ`, as every `K`-point of a group of finite type is.
