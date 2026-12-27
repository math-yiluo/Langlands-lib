# The rigid invariant on the torus of an admissible choice

Module `Langlands.Endoscopy.Rigid.InnerTwistTorusCocycle`.

## Source and purpose

In the proof of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 5.6 (pp. 601–606), the rigid invariant `inv(δ, δ')` of a stable conjugate `δ'` of
`δ ∈ G(F)` in a rigid inner twist is compared with the cocycles that enter the relative transfer
factor of Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§3.4. For that comparison one needs an explicit cocycle of the class of `inv(δ, δ')` in the
centralizer torus `S` of `δ`, written through the torus `T` of an admissible choice. This module
gives such a cocycle. Its results are derived lemmas, not numbered statements of the sources.

## Setting and notation

- `F` is a field, `K/F` Galois, `W` a `UExtension F K` with projection `W.proj` to `Gal(K/F)`,
  and `z : Z → G` a central subgroup scheme. A rigid inner twist `t : RigidInnerTwist W G z` has
  an isomorphism `t.iso` and a cocycle `t.cocycle` with values `t.cocycle.val.val w ∈ G(K)`;
  `t.twist` says that the twist of the Galois action is conjugation by these values.
- `a₀ : AlgebraicFundamentalGroup.Choice F G` gives the simply connected cover with map
  `coverPoints F K a₀ = π` on `K`-points. `IsInnerTwistCochain F K a₀ ψ⁻¹ u` says that
  `u : Gal(K/F) → G_sc(K)` realizes the inner twist `ψ⁻¹`, where `ψ` is `isoPoints t.iso`.
- `d : StableConjugate t δK` has a point `d.point` and a conjugator `d.conj = g` with
  `ψ⁻¹(d.point) = g δ g⁻¹`; `invariant hz hsurj d` is its rigid invariant.
- `XS` is a torus object with torus `S` and centre map `XS.z`, `iS : S → G`, and `κ : S(K) →
  G(K)_δ` is a Galois-equivariant bijection onto the centralizer of `δ` with `κ = iS` on
  `K`-points; `RigidH1.map W κ hκσ hκZ` is the induced map on rigid cohomology.
- `i : T → G` is a maximal torus, `choiceWithTorus a₀ i hi` the corresponding choice with torus
  `T`, simply connected torus `T_sc` and map `scToTorus : T_sc → T`; `torusPoints` and
  `scTorusPoints` are the maps on `K`-points into `G(K)` and `G_sc(K)`.
  `CentralizerLeTorus F K _ γT` says that the centralizer of the image of `γT ∈ T(F)` in `G(K)`
  lies in the image of `T(K)`.

## Contents

- `coverPoints_inv_mul_cocycle_mem_center`: if `u` realizes the inner twist `ψ⁻¹` of `t`, then
  `π(u(σ_w))⁻¹ · t.cocycle(w)` lies in the centre of `G(K)` for every `w`, with
  `σ_w = W.proj w`.
- `exists_rigidCocycle_eq_torusPoints`: let `cl` be a rigid class of `S` with
  `RigidH1.map W κ hκσ hκZ cl = invariant hz hsurj d`. Let `h, k ∈ G_sc(K)` satisfy
  `π(h) ψ⁻¹(d.point) π(h)⁻¹ = γ` and `π(k) δ π(k)⁻¹ = γ`, where `γ` is the image of `γT`; let
  `x(σ)`, `A(σ) ∈ T_sc(K)` have images `h u(σ) σ(h)⁻¹` and `k σ(k)⁻¹` in `G_sc(K)`; and let
  `φ : T ≅ S` satisfy `iS(φ(τ)) = π(k)⁻¹ i(τ) π(k)` on `K`-points. Then there are a
  representative `C` of `cl`, a point `τ ∈ T(K)` and `Y : W → S(K)` with
  `iS(Y(w)) = π(u(σ_w))⁻¹ · t.cocycle(w)` and
  `C(w) = φ(τ⁻¹ · σ_w(τ) · x̄(σ_w) · Ā(σ_w)⁻¹) · Y(w)`,
  where `x̄`, `Ā` are the images of `x`, `A` in `T(K)`.
- `torusCocycle_comparison`: let `scᵢ : T_{i,sc} → Tᵢ`, `φᵢ : Tᵢ → Sᵢ`, `fᵢ : Sᵢ → V`
  (`i = 1, 2`), `left : T_{1,sc} → U`, `right : T_{2,sc} → U` and `m : U → V` be morphisms of
  commutative group schemes over `F` with `left ≫ m = sc₁ ≫ φ₁ ≫ f₁` and
  `right ≫ m = sc₂ ≫ φ₂ ≫ f₂`; put `Fᵢ = scᵢ ≫ φᵢ ≫ fᵢ`. Suppose that, on `K`-points,
  `Cᵢ(w) = φᵢ(τᵢ⁻¹ σ_w(τᵢ) scᵢ(xᵢ(σ_w)) scᵢ(Aᵢ(σ_w))⁻¹) · Yᵢ(w)` for `τᵢ ∈ Tᵢ(K)`, that
  `f₁(Y₁(w)) = f₂(Y₂(w))`, that `B(σ) = left(x₁(σ))⁻¹ right(x₂(σ))` and that
  `e(σ) = m(B(σ)) F₁(A₁(σ)) F₂(A₂(σ))⁻¹`. Then
  `f₂(C₂(w)) = t⁻¹ f₁(C₁(w)) e(σ_w) σ_w(t)` with `t = f₁(φ₁(τ₁))⁻¹ f₂(φ₂(τ₂))`. This is the
  form of the hypothesis of `torusPairing_eq_mul_of_cocycle_comparison` (module
  `Langlands.Endoscopy.Rigid.CommonObjectPairing`).

## Proof

For `coverPoints_inv_mul_cocycle_mem_center`, the cochain condition at `σ_w` and `t.twist`
show that conjugation by `π(u(σ_w))` and conjugation by `t.cocycle(w)` agree on `G(K)`; a
group computation then shows that `π(u(σ_w))⁻¹ t.cocycle(w)` commutes with every element.

For `exists_rigidCocycle_eq_torusPoints`, write `p = π(k)`, `g = d.conj` and `ζ(w) =
π(u(σ_w))⁻¹ t.cocycle(w)`.

1. `iS` is injective on `K`-points, because `κ` is injective and agrees with `iS`.
2. The element `π(h) g p⁻¹` centralizes `γ`: `p⁻¹ γ p = δ` and `π(h) g δ g⁻¹ π(h)⁻¹ = γ`. By
   `CentralizerLeTorus` it is `i(τ₁)` for some `τ₁ ∈ T(K)`.
3. Choose a representative `C` of `cl`. Since the images of `C` and of the invariant cocycle in
   `G(K)_δ` define the same rigid class, there is `a ∈ G(K)_δ` with
   `g⁻¹ t.cocycle(w) σ_w(g) = a⁻¹ iS(C(w)) σ_w(a)`. As `κ` is surjective, `a = iS(s_a)`; put
   `τ_a = φ⁻¹(s_a)`, so that `i(τ_a) = p a p⁻¹` by the hypothesis on `φ`.
4. Each `ζ(w)` is central, hence lies in `G(K)_δ`, and `Y(w)` is its preimage under `κ`.
5. Take `τ = τ₁ τ_a⁻¹`. By injectivity of `iS` it suffices to compare images in `G(K)`. The
   images of `x̄(σ)` and `Ā(σ)` under `i` are `π(h) π(u(σ)) σ(π(h))⁻¹` and `p σ(p)⁻¹`
   (`torusPoints_scToTorus`). Using that `T(K)` is commutative (`Hom.commGroup`), the argument
   `τ⁻¹ σ(τ) x̄(σ) Ā(σ)⁻¹` equals `τ_a τ₁⁻¹ x̄(σ) σ(τ₁) σ(τ_a)⁻¹ Ā(σ)⁻¹`, whose image under
   `i` telescopes to `p a g⁻¹ π(u(σ)) σ(g) σ(a)⁻¹ p⁻¹`. Applying `iS ∘ φ` conjugates this by
   `p⁻¹`, and multiplying by `iS(Y(w)) = ζ(w)` gives `a g⁻¹ π(u(σ)) σ(g) σ(a)⁻¹ ζ(w)`. Since
   `ζ(w)` is central this equals `a g⁻¹ t.cocycle(w) σ(g) σ(a)⁻¹ = iS(C(w))`.

For `torusCocycle_comparison`, the images under `m` of `left(p)` and `right(p)` are
`F₁(p)` and `F₂(p)` by the hypotheses on `m`, and images of compositions are compositions of
images (`affinePointsTarget_apply`, `comp_groupHom_comp`). Expanding both sides with `map_mul`,
`map_inv` and the Galois equivariance `affinePointsTarget_smul`, and replacing `f₁(Y₁(w))` by
`f₂(Y₂(w))`, reduces the claim to an identity between nine elements of the commutative group
`V(K)` (`Hom.commGroup`); it is proved by passing to `Additive` and `abel`.
