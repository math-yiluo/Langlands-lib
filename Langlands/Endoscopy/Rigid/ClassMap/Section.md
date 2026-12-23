# Changing the section of an extension of `Γ` by `u`

Module `Langlands.Endoscopy.Rigid.ClassMap.Section`.

Let `1 → u(K) → W → Γ → 1` be an extension (`UExtension F K`). A continuous section `s` of
`W → Γ` gives a `2`-cocycle `ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹` with values in `u(K)`. Its class does
not depend on `s`; this is the usual independence of the section for group extensions (Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.2, which cites
[NSW08, Th. 2.7.7]). The module proves this independence in the form the class map
`ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` needs: after an algebraic Galois-equivariant homomorphism
`φ : u(K) → A`, with coboundaries in the sense of `IsTwoCoboundary`, that is, coboundaries of
locally constant `1`-cochains.

## Declarations

- `LevelTopology` supplies `compactSpace_U` and `continuous_levelProj`. The inverse limit
  is compact and each projection to a discrete level is continuous.
- `IsAlgebraicHom.isLocallyConstant_comp`: an algebraic homomorphism `φ = ψ ∘ levelProj i`
  composed with a continuous map `X → u(K)` is locally constant. This holds because
  `u_{E/F,n}(K)` is discrete.
- For a group `Γ` with a topology acting on a commutative group `A`:
  - `isTwoCoboundary_of_isLocallyConstant`: the coboundary `σ(b(τ)) b(στ)⁻¹ b(σ)` of a locally
    constant `b` is a coboundary.
  - `IsTwoCoboundary.congr`, `.mul`, `.inv`: coboundaries are closed under pointwise equality,
    products and inverses.
  - `isTwoCoboundary_mul_coboundary_iff`: multiplying a `2`-cochain by such a coboundary does not
    change whether it is a coboundary.
- `UExtension.exists_cochain_of_sections`: for continuous sections `s, s₀` with cocycles `ξ, ξ₀`,
  there is a continuous `e : Γ → u(K)` with `ξ(σ, τ) = e(σ) · σ(e(τ)) · ξ₀(σ, τ) · e(στ)⁻¹`.
  The proof takes `e(σ)` with `incl(e(σ)) = s(σ) s₀(σ)⁻¹`, an element of the kernel of the
  projection. `e` is continuous because `incl` is a closed embedding (`u(K)` is compact and `W`
  is Hausdorff). The identity follows from `incl(σ • x) = s₀(σ) incl(x) s₀(σ)⁻¹`
  (`UExtension.conj_incl`) and a group computation.
- `UExtension.exists_comp_cochain_of_sections`: after an algebraic Galois-equivariant `φ`,
  `φ ∘ ξ = (φ ∘ ξ₀) · δ(φ ∘ e)`, and `φ ∘ e` is locally constant.
- `UExtension.isTwoCoboundary_div_comp_iff`: for every `2`-cochain `c : Γ → Γ → A`, the cochain
  `c · (φ ∘ ξ_s)⁻¹` is a coboundary exactly when `c · (φ ∘ ξ_{s₀})⁻¹` is one.
