# The deck action of a finite geometric torsor is a Galois action

`Langlands/Geometry/ProEtaleTorsorGaloisAction.lean`, namespace
`Langlands.Geometry.EtaleTorsorTrace`.

Let `X` be a scheme, `Γ` a group and `Q : Action X.Etale Γ` an action of `Γ` on an étale
`X`-scheme `Q.V`, with deck transformations `deck Q γ : Q.V.left ⟶ Q.V.left` (from
`Langlands.Geometry.EtaleTorsorSectionTrace`). Suppose `Q` is a finite geometric torsor
(`IsFiniteGeometricTorsor X Q`, from `Langlands.Shimura.Coefficients.Etale`): `Γ` is finite, the
structure map `Q.V.hom` is finite and surjective, and any two geometric points of `Q.V` over the
same geometric point of `X` differ by exactly one element of `Γ`.

The weil-conjectures package defines a Galois action of `Γ` on `g : Y ⟶ X`
(`AlgebraicGeometry.ProEtale.IsGaloisAction g ρ`, in
`WeilConjectures.SixFunctors.ProEtale.GaloisCoverTrace`) as a family `ρ : Γ → (Y ⟶ Y)` such that
any two morphisms `a b : T ⟶ Y` with `a ≫ g = b ≫ g` agree, on the members `U i` of an open
cover of `T` indexed by `Γ`, up to `ρ i`: `(U i).ι ≫ b = (U i).ι ≫ a ≫ ρ i`. Equivalently, the
graphs of the `ρ i` cover `Y ×_X Y`. The package's Galois trace (`derivedGaloisTrace`) asks
for such an action composing covariantly, `ρ a ≫ ρ b = ρ (a * b)`. Deck transformations compose
contravariantly, so the action this module provides is `a ↦ deck Q a⁻¹`.

## Declarations

- `deck_comp_deck Q a b : deck Q a ≫ deck Q b = deck Q (b * a)`.
- `deck_inv_comp_deck_inv Q a b : deck Q a⁻¹ ≫ deck Q b⁻¹ = deck Q (a * b)⁻¹`, the
  composition hypothesis of the package's Galois trace for `ρ a = deck Q a⁻¹`.
- `deck_inv_comp Q a : deck Q a⁻¹ ≫ Q.V.hom = Q.V.hom`.
- `isGaloisAction_deck_inv (hQ : IsFiniteGeometricTorsor X Q) :
  ProEtale.IsGaloisAction Q.V.hom (fun a => deck Q a⁻¹)`.

## Proofs

`deck_comp_deck`. `deck Q γ` is the underlying morphism of `(Q.ρ γ).asHom`, and `Q.ρ` is a
monoid homomorphism into the endomorphism monoid, whose multiplication is composition in the
opposite order (`End.mul_asHom`).

`deck_inv_comp_deck_inv` follows from `deck_comp_deck` and `(a * b)⁻¹ = b⁻¹ * a⁻¹`.
`deck_inv_comp` is `deck_comp` at `a⁻¹`.

`isGaloisAction_deck_inv`. Let `a b : T ⟶ Q.V.left` have the same composite to `X`. For each
`i : Γ` the pair `(b, a ≫ deck Q i⁻¹)` defines `h i : T ⟶ Q.V ×_X Q.V`. The open set `U i` is the
preimage under `h i` of the range of the diagonal of `Q.V.hom`; the diagonal is an open
immersion because `Q.V.hom` is étale, so its range is open.

- The `U i` cover `T`. Take a point `x` of `T` and the geometric point `p` of `T` at `x` with
  values in a separable closure `Ω` of the residue field. The geometric points `p ≫ a` and
  `p ≫ b` of `Q.V` lie over the same geometric point of `X`. The torsor condition gives `γ` with
  `p ≫ a ≫ deck Q γ = p ≫ b`. Then `p ≫ h γ⁻¹ = p ≫ b ≫ diagonal`, checked on the two
  projections, so `h γ⁻¹ x` is the image of `b x` under the diagonal, and `x ∈ U γ⁻¹`.
- On `U i` the two maps agree up to `deck Q i⁻¹`. The composite `(U i).ι ≫ h i` has range in
  the range of the diagonal, so it lifts through the diagonal (`IsOpenImmersion.lift`).
  Composing the lift with the two projections, both of which restrict to the identity on the
  diagonal, gives `(U i).ι ≫ b = (U i).ι ≫ a ≫ deck Q i⁻¹`.

## Sources

That the graphs of the deck transformations cover `Y ×_X Y` is the standard description of a
finite étale Galois covering with group `Γ`: `Y ×_X Y` is the disjoint union of copies of `Y`
indexed by `Γ`. The argument at geometric points follows the proof of `torsor_graphs_cover` in
`Langlands.Geometry.EtaleTorsorGaloisCovering`. Here it is carried out for arbitrary schemes `T`,
with open subschemes in place of étale covering families.
