# The diagonal torus of `SL₂` (KP Example 14.0.3 and Proposition 14.6.2)

This module states `Langlands.Geometry.Building.SpecialLinearDiagonalTorusExampleStatement`, an
interface test for the definitions of `Langlands.Geometry.Building.Admissible.Maps` and
`Langlands.Geometry.Building.Admissible.Adapted`: KP Example 14.0.3 and the non-uniqueness of
Proposition 14.6.2 in the smallest interesting case. It states the result and does not prove it.

## The objects

- `H = SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)`, the Library's `SL₂` over `F`.
- `T = (splitTorus.commGroupScheme (Spec F) (ULift (SpecialLinear.OffPivot 0))).toGrp`, a split
  torus of rank one, and `e = SpecialLinear.diagonalTorus 0 : T ⟶ H`, which sends the coordinate
  `τ` (indexed by the entry `1 ≠ 0` of `Fin 2`) to the diagonal matrix `diag(τ⁻¹, τ)`: the diagonal
  split torus of `SL₂`.
- The affineness instance for `T` is supplied in the statement by `isAffineHom_splitTorus_spec`.
  The connected reductivity of `T` and of `SL₂` enters as the hypotheses `hT` and `hH`, which are
  needed to form the assignment's data; both groups are connected reductive.
- `B_T = 𝔅.buildingData F T hT` and `B_H = 𝔅.buildingData F H hH` for a valid KP building
  assignment `𝔅`.
- The split component of the split torus `T` is `T` itself, so adapted pairs are taken with
  `a_G = 𝟙 T`.

## Statement

1. There is no `e`-admissible map `B(T) → B(H)` of reduced buildings.
2. There is an `e`-admissible map `B̃(T) → B̃(H)` of enlarged buildings.
3. There are `x̃ ∈ B̃(T)` and `ỹ₁ ≠ ỹ₂` in `B̃(H)` with `(x̃, ỹ₁)` and `(x̃, ỹ₂)` adapted, and
   `e`-admissible maps `θ₁`, `θ₂` with `θ₁ x̃ = ỹ₁` and `θ₂ x̃ = ỹ₂`; moreover `θ₂` is not equal to
   `centralTranslate w ∘ θ₁` for any `w ∈ V(A_H) = CentralFactor H`.

## Relation to the source

KP Example 14.0.3 (printed p.491): "Consider `H = SL₂` and `G` the diagonal split torus, with `f`
being the inclusion. Then `B(G)` is a single point, while `B(H)` is a regular tree. Giving an
`f`-equivariant map `B(G) → B(H)` is then equivalent to giving a point of `B(H)` fixed under
`G(k)`. There does not exist such a point. On the other hand, `B̃(G) = ℝ`, while the apartment in
`B̃(H) = B(H)` corresponding to `G` is an affine space over `ℝ`. The choice of a point of the
apartment of `G` identifies this apartment with `ℝ`, and hence with `B̃(G)`, in a
`G(k)`-equivariant way." Items 1 and 2 are these two assertions.

Item 3 is the non-uniqueness. Here `M = Z_H(A_G) = T`, the adapted second points for a given
`x̃` are the points of the apartment of `T`, and by Proposition 14.6.2(1) two of them give
different admissible embeddings (the embeddings `x̃ + v ↦ ỹᵢ + v`, different choices of the point
in the source's sentence above). The group `SL₂` has no nontrivial rational characters, so
`V(A_H) = CentralFactor H` is zero and translation by `V(A_H)`, which relates the admissible maps
in the isomorphism and quotient cases (KP Lemma 14.0.5, Proposition 14.1.1; see
`AdmissibleCentralTranslateStatement`), does not relate `θ₁` and `θ₂`: the non-uniqueness here
comes from the choice of the adapted pair. The last clause of item 3 states this.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Example 14.0.3 and
Lemma 14.0.5 (printed p.491 / PDF p.522), Definition 14.5.1 (printed p.500), Propositions 14.6.1
and 14.6.2 (printed pp.502–504). The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
