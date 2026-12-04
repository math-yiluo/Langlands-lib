# Coefficient conjugation of admissible maps over the maximal unramified extension

Let `K/k` be a field extension, `G` and `H` groups over `k`, and `f : G → H` a homomorphism. The
proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Proposition 14.7.1 conjugates an
admissible embedding `θ : B̃(G_K) → B̃(H_K)` by the coefficient actions of `Γ = Aut(K/k)`. The
conjugate `σ ⋆ θ = σ ∘ θ ∘ σ⁻¹` is again admissible. This module defines the conjugation and
proves that it preserves admissibility (KP Definition 14.0.1) for integer-valued building data.

## The central factor

The central factor of the enlarged building of `G_K` is
`V(A_{G_K}) = Hom(X^*_K(G_K), ℝ)` (`IntegerValuationBuildingData.EnlargedCentral`). The Galois
action on rational characters (`rationalCharacters.galoisRepresentation`) induces the dual action
`(σ c)(χ) = c(σ⁻¹ χ)` (`centralGaloisMap`). `centralGaloisAction` packages it as a homomorphism
from `Aut(K/k)` to real linear automorphisms.

`centralGaloisMap_smul` shows `σ(g · c) = σ(g) · σ(c)` for `g ∈ G(K)`, where `σ(g)` is the
coefficient conjugate `rationalConjugate`. It assumes that `σ` preserves the order of the
valuation `v` of `K` on units. Here `g` acts on the central factor by
`(g · c)(χ) = c(χ) − ord_v χ(g)` (`EnlargedCentral.smul_apply`). For `χ = σ ψ` one has
`χ(σ g) = σ(ψ(g))` (`rationalCharacterEval_rationalConjugate_of_eq`), whose order is that of
`ψ(g)`. The proof names the character `ψ = σ⁻¹ χ` by `generalize` before comparing the two values.

## Conjugation data on a building datum

The structure `CoefficientConjugation B` on an integer-valued building datum `B` of `G_K`
consists of the following data:

- an action `reduced` of `Aut(K/k)` on the reduced building with
  `σ(g · x) = σ(g) · σ(x)`;
- an action `apartment` on the base apartment by real affine automorphisms with
  `σ(apartmentMap x) = apartmentMap(σ x)`;
- a linear action `cocharacter` on `V(S)`, for the chart torus `S` of `B`, giving the linear parts
  of the apartment action on the translation space, the quotient of `V(S)` by the common kernel
  of the roots (`TranslationSpace`);
- compatibility `central_cocharacter` of `cocharacter` with `centralGaloisMap` on the central
  component of the enlarged translation `V(S) → TranslationSpace × V(A_{G_K})`.

From these, `CoefficientConjugation.enlarged` acts on `B̃ = B × V(A_{G_K})` by the product of the
reduced and central actions. It is a group action (`enlarged_mul`, `enlarged_one`) that is
semilinear for `G(K)` (`enlarged_smul`). It is affine on the enlarged base apartment, with
linear part `cocharacter σ` on enlarged translations (`enlargedApartment_vadd`). It also
intertwines the translated apartment maps
`x ↦ g · (apartmentMap x.1, x.2)` (`enlarged_enlargedTranslatedApartmentMap`).

## Conjugation of maps

`CoefficientConjugation.conj Γ Γ' σ θ = Γ'(σ) ∘ θ ∘ Γ(σ⁻¹)` defines an action of `Aut(K/k)` on
maps of enlarged buildings (`conj_mul`, `conj_one`).

`isAdmissibleEnlargedMap_conj` shows that `σ ⋆ θ` is admissible for `f_K` when `θ` is. It
assumes that `σ` preserves the order of `v` and that the coefficient actions respect the
chart-torus squares of `f_K`. That is, for each square `(g, h, φ)` there is a torus map `φ'` with
square `(σ g, σ h, φ')` and `φ'_ℝ ∘ σ = σ ∘ φ_ℝ` on `V(S)`.

- Equivariance: `σ ⋆ θ (g x) = σ θ(σ⁻¹(g) σ⁻¹ x) = σ(f(σ⁻¹ g)) · (σ ⋆ θ)(x)`, and
  `σ(f(σ⁻¹ g)) = f(g)` (`rationalConjugate_map`).
- Apartments: for the chart at `g`, take the square of `θ` at `σ⁻¹ g` with its affine map `a`.
  The hypothesis gives the torus map `φ'` for `(g, σ h)`. The new affine map is
  `σ ∘ a ∘ σ⁻¹` on enlarged base apartments. It satisfies the chart identity by
  `enlarged_enlargedTranslatedApartmentMap`. It satisfies the translation law with
  `φ'_ℝ` by `enlargedApartment_vadd` and the compatibility of `φ'`.

The companion module `DescentUnramifiedConjugation` supplies these hypotheses for the building
data of the maximal unramified extension of a local field.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1, printed
p. 490 (PDF p. 521); Proposition 14.7.1, printed pp. 504–505 (PDF pp. 535–536); the enlarged
building, §4.3.5; the Galois action on the central factor and on the enlarged building, §9.2 and
§9.2.1, printed pp. 325–326 (PDF pp. 356–357).
