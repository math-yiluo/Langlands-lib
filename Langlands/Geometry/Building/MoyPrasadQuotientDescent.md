# Descent of Moy–Prasad quotient isomorphisms to fixed points

`hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives` proves the
group-theoretic step at the end of the proof of KP Theorem
13.5.1 (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, printed
p. 476). There an isomorphism `G(K)_{x,r} / G(K)_{x,s} → 𝔤(K)_{x,r} / 𝔤(K)_{x,s}`
over the maximal unramified extension `K` of `k` is `Gal(K/k)`-equivariant. It
descends to `k` once the `Gal(K/k)`-fixed points of both quotients are the
corresponding quotients over `k`. KP obtains this from the vanishing of
`H¹(Gal(K/k), G(K)_{x,s})` and `H¹(Gal(K/k), 𝔤(K)_{x,s})`.

The theorem takes as hypotheses the two identifications supplied by
vanishing of `H¹`. Every fixed class of each quotient contains a rational
element. The resulting group-theoretic argument applies to the
filtrations of tori and of centralizers of maximal split tori.

## Setting

- `Γ` is a type of operators, with no group structure required. It acts by
  arbitrary maps `act : Γ → G → G` on a group `G` and `actV : Γ → V → V` on an
  additive commutative group `V`.
- `ι : G' →* G` and `κ : V' →+ V` are homomorphisms with values in the fixed
  points: `act σ (ι x) = ι x` and `actV σ (κ X) = κ X` for all `σ`. In the
  application, `G'` and `V'` are the points and the Lie algebra over the base
  field, and `ι`, `κ` are the base-change maps.
- `H₂ ≤ H₁` are subgroups of `G`, and `g₂ ≤ g₁` are additive subgroups of `V`.
- `Q` is an additive commutative group, `φ : H₁ →* Multiplicative Q` is
  surjective with kernel `H₂` (as a subgroup of `H₁`), and `q : g₁ →+ Q` is
  surjective with `q X = 0 ↔ X ∈ g₂`. Together, `φ` and `q` present an
  isomorphism `H₁ / H₂ ≅ g₁ / g₂`. Here `Q` is any model of the quotient
  `g₁ / g₂`, for example a quotient module.

`HasMoyPrasadQuotientIso H₁ H₂ g₁ g₂` (module
`Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement`) means that there
is a surjective homomorphism `H₁ → Multiplicative (g₁ / g₂)` with kernel `H₂`.

## The theorem

Assume, besides the setting:

- `MoyPrasadQuotientEquivariant act actV φ q` packages the relational form of
  equivariance used in `MinimalCongruentMoyPrasadGaloisStatement`. If
  `φ g = ofAdd (q X)`, then for every `σ`, `act σ g ∈ H₁`,
  `actV σ X ∈ g₁`, and `φ (act σ g) = ofAdd (q (actV σ X))`. This
  condition is the hypothesis `hequiv`.
- `hP`: if `g ∈ H₁` and `g⁻¹ · act σ g ∈ H₂` for every `σ`, then `g · h` lies in
  the range of `ι` for some `h ∈ H₂`.
- `hL`: if `X ∈ g₁` and `actV σ X - X ∈ g₂` for every `σ`, then `X + Y` lies in
  the range of `κ` for some `Y ∈ g₂`.

Then `HasMoyPrasadQuotientIso (H₁.comap ι) (H₂.comap ι) (g₁.comap κ) (g₂.comap κ)`.

For base-change embeddings of points and Lie algebras, the inverse images
are the base-field filtrations and the conclusion is the isomorphism over the
base field.

## Proof

1. The composite `κ⁻¹(g₁) → g₁ → Q` has kernel `κ⁻¹(g₂)`, so it induces an
   injective homomorphism `κq` from the quotient `κ⁻¹(g₁) / κ⁻¹(g₂)` to `Q`.
2. Let `ψ` be the composite `ι⁻¹(H₁) → H₁ → Q`. For `g ∈ ι⁻¹(H₁)`, choose `X`
   with `q X = φ (ι g)`. Equivariance and the fact that `ι g` is fixed show that
   `actV σ X - X ∈ g₂` for every `σ`. By `hL` some `X + Y` with `Y ∈ g₂` is
   `κ X'`, and `κq` sends the class of `X'` to `ψ g`. So every value of `ψ` lies
   in the image of `κq`.
3. Since `κq` is injective, `ψ` factors as `κq ∘ φ'` for a unique map `φ'`.
   This `φ'` is a homomorphism from `ι⁻¹(H₁)` to the quotient
   `κ⁻¹(g₁) / κ⁻¹(g₂)`, and its kernel is the kernel of `ψ`, which is
   `ι⁻¹(H₂)`.
4. For surjectivity, given `X ∈ κ⁻¹(g₁)`, choose `g ∈ H₁` with `φ g = q (κ X)`.
   Equivariance and the fact that `κ X` is fixed show that
   `g⁻¹ · act σ g ∈ H₂` for every `σ`. By `hP`, some `g · h` with `h ∈ H₂` is
   `ι g'`. Then `φ (ι g') = φ g`, so `φ' g'` is the class of `X`.
