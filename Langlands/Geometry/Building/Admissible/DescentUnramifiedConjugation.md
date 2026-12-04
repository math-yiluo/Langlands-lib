# Coefficient conjugation on the unramified building data

Let `F` be a nonarchimedean local field and `K = inertiaFixedField F` its maximal unramified
extension. Let `G` be a group over `F`, and let `T` be an `F`-torus of `G` with `i : T → G`
such that `T_K` is a maximal `K`-split torus of `G_K`. Let `D` be an apartment class of `T_K`
satisfying V 6 for the normalized valuation of `K`, with centralizer datum `C`. When `D` is
stable under `Aut(K/F)` (`KPApartmentData.GaloisStable`), the Library's module
`UnramifiedBuildingDescentReduction` gives an action of `Aut(K/F)` on the reduced building of the
datum `UnramifiedBuildingDescent.buildingData`. This action is semilinear for coefficient
conjugation of points (`semilinearData`).

`UnramifiedBuildingDescent.coefficientConjugation` packages this action as a
`CoefficientConjugation` from the module `DescentGaloisConjugate`. Its data are:

- the reduced action `(semilinearData …).action` with its semilinearity and its compatibility
  with the apartment map;
- the affine action `KPApartmentData.galoisAffineAction` on the apartment;
- the Galois action `galoisCocharacterAction F K T` on `V(T_K)`. Its quotient on the translation
  space is the linear part of the affine action, by definition.

The remaining field is `restrictionEvaluation_galoisCocharacterAction`. The central component of
the enlarged translation of `w ∈ V(T_K)` is the functional `χ ↦ ⟨χ|_{T_K}, w⟩` on `X^*_K(G_K)`.
The lemma says that the Galois action on `V(T_K)` corresponds to the dual action
`centralGaloisMap` on these functionals. It combines `eval_galoisCocharacterAction_right`,
`⟨χ, σ w⟩ = ⟨σ⁻¹ χ, w⟩`, with the compatibility of restriction of characters with the Galois
actions (`IntegerValuation.characterRestriction_galoisRepresentation`).

This is the coefficient action of `Γ = Gal(K/F)` on `B̃(G_K)` in the proof of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Proposition 14.7.1.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.7.1, printed
pp. 504–505 (PDF pp. 535–536), and the Galois action on the building over the maximal unramified
extension, §9.2.
