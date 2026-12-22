# Exactness of (3.5) at `Hom(u, Z)^Γ`

`transgression` proves `TransgressionStatement` (module
`Langlands.Endoscopy.Rigid.CohomologyStatement`): Kaletha, *Rigid inner forms of real and
p-adic groups*, Ann. of Math. 184 (2016), Lemma 3.3 (printed p. 574). For any extension `W`
of `Γ = Gal(K/F)` by `u`, a continuous section `s` of `W → Γ` with
`ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹`, a commutative group `G` with a Galois action and a
Galois-stable subgroup `Z`, an invariant algebraic homomorphism `φ : u → Z` is the restriction
of a class of `H¹(u → W, Z → G)` exactly when `σ, τ ↦ φ(ξ_s(σ, τ))` is the coboundary of a
locally constant `1`-cochain `b : Γ → G` (`IsTwoCoboundary`). The proof follows the source's argument; the hypothesis that the
Galois action on `G` is smooth is not used.

## Topology of `u` and the coordinates of `W`

The helper results are in the namespace `Langlands.Endoscopy.Rigid.Transgression`.

- `levelU_finite`: each level `u_{E/F,n}(K)` is finite, being a quotient of
  `R_{E/F}[n](K)`, which injects into the maps from the finite group `Γ_{E/F}` to the finite
  group of `n`-th roots of unity of `K`.
- `compactSpace_U`: `u(K)` is compact. The compatible families form a closed subset of the
  product of the finite discrete levels, each condition `p(x_j) = x_i` being an equality of
  continuous maps into a discrete space.
- `continuous_levelProj` and `IsAlgebraicHom.isLocallyConstant`: the projections
  `u → u_{E/F,n}` are continuous, so a homomorphism factoring through a finite level is locally
  constant.
- `isClosedEmbedding_incl`: `u → W` is a continuous injection from a compact space into a
  Hausdorff space, hence a closed embedding.
- `coord`: for `w ∈ W` with image `σ`, `w s(σ)⁻¹` lies in the kernel of `W → Γ`, which is the
  image of `u`; `coord w` is its preimage, so `w = coord(w) · s(σ)` (`incl_coord`). This is the
  decomposition `W ≅ u × Γ` of the source. `continuous_coord`: `coord` is continuous, since its
  composite with the embedding `u → W` is `w ↦ w s(σ)⁻¹`, which is continuous.
- `coord_mul`: `coord(v w) = coord(v) · σ(coord(w)) · ξ_s(σ, τ)` for `v, w` with images
  `σ, τ`. Both sides are compared after the injective map `u → W`, using
  `s(σ) x s(σ)⁻¹ = σ(x)` (the condition `conj_incl` of `UExtension`) and the definition of
  `ξ_s`.
- `coord_incl`: `coord(x) = x · ξ_s(1, 1)⁻¹` for `x ∈ u`, because `ξ_s(1, 1)` maps to `s(1)`.

## Restrictions give coboundaries

Let `z` be a rigid cocycle whose restriction to `u` is `φ`, and put `b(σ) = z(s(σ))`; `b` is
locally constant because `z` is and `s` is continuous. Applying the cocycle identity of `z`
(on which `W` acts through `W → Γ`) to both sides of `ξ_s(σ, τ) · s(στ) = s(σ) s(τ)` and using
that `u` acts trivially gives `φ(ξ_s(σ, τ)) · b(στ) = b(σ) · σ(b(τ))`, which is the coboundary
identity `φ(ξ_s(σ, τ)) = σ(b(τ)) · b(στ)⁻¹ · b(σ)` since `G` is commutative.

## Coboundaries give restrictions

Conversely let `b` be locally constant with `φ(ξ_s(σ, τ)) = σ(b(τ)) · b(στ)⁻¹ · b(σ)`, that
is, `φ(ξ_s(σ, τ)) · b(στ) = b(σ) · σ(b(τ))`. Define `z(w) = φ(coord(w)) · b(σ)` for `w` with
image `σ`.

- Cocycle identity: by `coord_mul`, the Galois equivariance of `φ` and the identity above,
  `z(v w) = φ(coord v) · σ(φ(coord w)) · b(σ) · σ(b(τ)) = z(v) · σ(z(w))`.
- Restriction: by `coord_incl`, `z(x) = φ(x) · φ(ξ_s(1, 1))⁻¹ · b(1) = φ(x)` for `x ∈ u`, since
  the identity at `σ = τ = 1` gives `φ(ξ_s(1, 1)) = b(1)`.
- Local constancy: `w ↦ φ(coord(w))` is locally constant because `φ` is algebraic and `coord`
  is continuous, and `w ↦ b(σ)` is locally constant because `W → Γ` is continuous.

So `z` is a rigid cocycle with restriction `φ`, and the restriction of its class is `φ`.
