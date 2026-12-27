# Kaletha's factor (5.1) is an absolute transfer factor for the inner form

Module `Langlands.Endoscopy.Rigid.LanglandsShelstadTransferProof`.

## Result

This module proves `Langlands.Endoscopy.Rigid.RigidFactorWeilTransferStatement` from
`Langlands.Endoscopy.Rigid.WeilTransferStatement`. This is the second assertion of Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), Proposition 5.6,
for a nonarchimedean local field `F` of characteristic zero (proof on pp. 601–606).
We use `IsPinnedRigidDatum` and `Weil.IsQuasiSplitTransferData` with common sections and
pinnings, a continuous dense homomorphism to `Gal(K/F)` and the correspondence for tori.
Let `t = (ψ, z)` be a rigid inner twist of a quasi-split `G` and `u` a cochain in `G_sc(K)`
realizing `ψ⁻¹`. Take a factor `Δ` normalized at a strongly regular matching pair with
an admissible choice and nonzero value. At two strongly regular matching pairs
`(γ₁, δ'₁)`, `(γ₂, δ'₂)` for the inner form (`IsStrongRigidMatch`), let `v₁`, `v₂` be values
of Kaletha's factor (5.1) (`IsRigidFactorValue`), and let `r` be a value of the
Langlands–Shelstad relative factor `Δ(γ₁, δ'₁; γ₂, δ'₂)` for the inner form
(`IsInnerFormRelativeFactorValue`). Then `v₁ = v₂ r`.

## Declarations

- `IsRigidFactorTerms.exists_choiceCocycle`: one value of (5.1) written on the torus of an
  admissible choice (see below).
- `cocycle_identity`: `a b (c d) (e f)⁻¹ = a c e⁻¹ (b d f⁻¹)` in a commutative group, used for the
  cocycle condition of a product of cocycles.
- `coverPoints_scTorusPoints_mem_center`: if `x ∈ T_sc(K)` is central in `G_sc(K)`, its image in
  `G(K)` is central. Every `g ∈ G(K)` is `π(h) t` with `h ∈ G_sc(K)` and `t ∈ T(K)`
  (`exists_coverPoints_mul_torusPoints`); `π(x)` lies in the commutative group `T(K)` and
  commutes with `π(h)`.
- `iS_phi_scToTorus_eq`: if `i_S ∘ φ = Int(g⁻¹) ∘ i` on `K`-points and `x ∈ T_sc(K)` is central in
  `G_sc(K)`, then `i_S(φ(x)) = π(x)`.
- `rigidFactorTransfer_of_isWhittakerNormalized` proves the identity for
  `Δ = ε Δ_0` on strongly regular points with admissible choices (`IsWhittakerNormalized`).
  It uses `IsRefinedEndoscopicDatum` and `Weil.IsQuasiSplitTransferData`. It allows any
  `ε ∈ ℂ`. The rigid terms give the centralizers needed in the proof, and the relative factor
  supplies both choices. Thus this lemma needs no separate matching hypotheses.
- `rigidFactorWeilTransfer` proves `RigidFactorWeilTransferStatement`. It takes the refined
  datum from `IsPinnedRigidDatum.refined`. The admissible choice at the normalizing pair
  gives Whittaker normalization by `IsTransferFactorAt.isWhittakerNormalized` in
  `Langlands.Endoscopy.Rigid.StronglyRegularTerms`. The preceding lemma applies directly.

## The values of (5.1) on the torus of a choice

`IsRigidFactorTerms.exists_choiceCocycle` takes the terms `(a, b)` of one value of (5.1) at
`(γ, δ')`: a point `δ ∈ G(F)` with `g δ g⁻¹ = ψ⁻¹(δ')`, an object `X_S` of Kaletha's category
`𝒯` whose torus `S` maps by `i_S` onto the centralizer of `δ`, a rigid class with image
`inv(δ, δ')`, a dual element `ṡ_S`, `a = Δ(γ, δ)` and `b = ⟨[C], ṡ_S⟩`. It also takes choices `c`
admissible at `(γ, c.imageInG)` and `h ∈ G_sc(K)` with `π(h) ψ⁻¹(δ') π(h)⁻¹ = c.imageInG` and
`x(σ) = h u(σ) σ(h)⁻¹ ∈ T_sc(K)`; these are the data of the relative factor. The proof:

1. The centralizer of `δ` in `G(K)` is `i_S(S(K))`, so `δ` is strongly regular
   (`isStronglyRegularPoint_of_centralizer`). The element `π(h) g` conjugates `δ` to
   `c.imageInG`, so the centralizer of `c.imageInG` lies in `T(K)`
   (`centralizerLeTorus_of_conj`) and `c` is admissible at `(γ, δ)` as well
   (`IsQuasiSplitChoice.of_conj`).
2. Whittaker normalization gives `a = Δ(γ, δ) = ε Δ_0(γ, δ; c) = ε Δ_qs(c) d`, where `Δ_qs(c)` is
   the product of the other factors (`deltaQuasiSplitPart`) and `d = Δ_III,1(δ; c)`. Its witnesses
   (`isDeltaIIIOneValue_deltaIIIOne`) are `k ∈ G_sc(K)` with `π(k) δ π(k)⁻¹ = c.imageInG` and a class
   `[A]`, `A(σ) = k σ(k)⁻¹`, whose Tate–Nakayama value at the restriction of `s_T` is `d⁻¹`.
   `Δ_qs(c) ≠ 0` by `deltaQuasiSplitPart_ne_zero`.
3. `exists_dualTorus_transport_of_isAdmissibleEmbedding` gives an isomorphism `φ : T ≅ S` over `F`
   with `i_S ∘ φ = Int(π(k)⁻¹) ∘ i`, compatible with the embeddings of the tori of `H`;
   `IsTransportedRefinement.apply_mk_latticeMap_of_dualTorus` gives `ṡ_S(q_* λ) = s_T(φ⁻¹ λ)`, and
   `groupHom_comp_quotient_of_torusIso` the compatibility with the quotients `S̄ → H̄`.
4. `exists_rigidCocycle_eq_torusPoints` writes a cocycle of the rigid class as
   `C(w) = φ(τ⁻¹ σ_w(τ) x(σ_w) A(σ_w)⁻¹) Y(w)` with `i_S(Y(w)) = π(u(σ_w))⁻¹ z(w)`.

## Proof of the main theorem

Write `v₁ = a₁ b₁⁻¹`, `v₂ = a₂ b₂⁻¹` and unpack `r = Δ_qs(c₁) Δ_qs(c₂)⁻¹ R`, where `c₁`, `c₂` are
the choices of the relative factor and `R = ⟨inv(γ₁, γ₂), s_U⟩` is its term `Δ_III,1`, the
Tate–Nakayama value of the class `B(σ) = left(x₁(σ))⁻¹ right(x₂(σ))` of the quotient `U` of
`T_{1,sc} × T_{2,sc}` by the antidiagonal centre. Applying the side lemma at both points gives
`aᵢ = ε Δ_qs(cᵢ) dᵢ` and the data `φᵢ, Aᵢ, Cᵢ, Yᵢ`. It remains to prove `b₂ = b₁ R d₁⁻¹ d₂`;
then `v₁ = v₂ r` is an identity of complex numbers (`field_simp`, using `Δ_qs(c₂) ≠ 0` and that
`b₁, R, d₁, d₂` are units).

1. `exists_commonTorsionObject_of_choices` gives a torus `V` with `p : S₁ × S₂ → V` killing the
   pairs `(y₁, y₂)` with `i_{S₂}(y₂)` central and `i_{S₁}(y₁) = i_{S₂}(y₂)⁻¹`, an object of `𝒯`
   on `V` receiving morphisms from `X_{S₁}` and `X_{S₂}`, a retraction `ρ : V_K → S_{1,K}`, and a
   dual element `s'` compatible with `ṡ_{S₁}`, `ṡ_{S₂}` and with `s_{T₁}` through `ρ`.
2. The maps `pᵢ : T_{i,sc} → Tᵢ → Sᵢ → V` agree on the common centre of `G_sc` by
   `iS_phi_scToTorus_eq` and `coverPoints_scTorusPoints_mem_center`. Thus
   `p₁(z⁻¹) p₂(z) = 1` on the antidiagonal centre. Their product factors through `U`
   by a morphism `m : U → V` over `F` (`exists_hom_of_isInvariantQuotient`).
3. The comparison cocycle `e(σ) = m(B(σ)) p₁(A₁(σ)) p₂(A₂(σ))⁻¹` of `V(K)` is locally constant,
   and `hasTorusValue_comparisonCocycle` computes its Tate–Nakayama value at `s'` as `R d₁⁻¹ d₂`.
4. The parts `Y₁`, `Y₂` have the same image in `V(K)`, since `p` kills `(Y₁(w)⁻¹, Y₂(w))`
   (`coverPoints_inv_mul_cocycle_mem_center`); then `torusCocycle_comparison` shows that the
   images of `C₂` and `C₁` in `V` differ by `e` up to a coboundary, and
   `torusPairing_eq_mul_of_cocycle_comparison` gives `b₂ = b₁ · TN([e], s') = b₁ R d₁⁻¹ d₂`.

## Remarks on the route

Kaletha's proof enlarges the central subgroup `Z` so that it contains `Z(G_der)` (at the start of
the proof of the second assertion: "Thus we assume that `Z` contains `Z(G_der)`"). The proof here keeps `Z` and compares the
two rigid classes in the common object on `V`. The dual element `s'` there is defined through the
retraction `ρ`, which is the identity on `S₁` and on `S₂` the isomorphism
`φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹ : S_{2,K} ≅ S_{1,K}` built from the conjugating isomorphisms `e`, `e'` of the
pinned torus of `G` that enter the element `s_U` of the relative factor.
