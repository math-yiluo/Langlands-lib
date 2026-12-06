# Intertwining of twists of derived cone triangles by tensor products

Module `Langlands.CategoryTheory.DerivedConeTensorTwistIntertwining`,
namespace `Langlands.DerivedTensorCone`. It imports
`Langlands.CategoryTheory.DerivedConeTensorTriangle` and
`Langlands.CategoryTheory.FunctorialConeTwistIntertwining`.

The setting is that of the module `DerivedConeTensorTriangle`: `τ : F ⟶ G`
is a natural transformation of additive functors between Grothendieck abelian
closed braided monoidal categories `C`, `D` with derived categories and
functorial flat resolutions, `T = DerivedCone.derivedConeTriangle τ`,
`Λ : D(C) ⥤ D(D)`, and `θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ` has
components `T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)`. The identifications `e₁`, `e₂` of the
first two vertices of `T` with `F'`, `G'` (compatible with `α : F' ⟶ G'`,
hypothesis `hα`) and distinguished triangles `F' X ⟶ G' X ⟶ Z X ⟶ F' X[1]`
(hypothesis `hd`) define the twist
`tensorTwist e₁ e₂ hα hd θ X Y g : Z X₀ ⟶ Z X ⊗ Λ(Y)` for `g : X₀ ⟶ X ⊗ Y`.
`H` below is the functorial cone `FunctorialCone.ofTriangleFunctor T e₁ e₂ hα`
of `α`, whose third vertices are those of `T`.

* `tensorRightIntertwining L M s`: for a monoidal functor `L : D ⥤ D` and a
  map `s : L(M) ⟶ M`, the natural transformation
  `L(- ⊗ M) ⟶ L(-) ⊗ M` given by the inverse tensorator of `L` followed by
  `L(-) ◁ s`.
* `tensorTwist_intertwining e₁ e₂ hα hd θ X Y g L s a₀ a a' hg hd' hθ`: let
  `L` be a monoidal endofunctor of `D(D)`, `s : L(Λ Y) ⟶ Λ Y`, and `a₀`, `a`,
  `a'` maps `L(cone) ⟶ cone` on the third vertices of `T` at `X₀`, `X` and
  `X ⊗ Y`. Suppose that
  - `g` intertwines `a₀` with `a'`:
    `hg : L(T(g)₃) ≫ a' = a₀ ≫ T(g)₃`;
  - the third component `θ₃` of `θ` at `(X, Y)` intertwines
    `μ⁻¹ ≫ (a ⊗ s)` with `a'`:
    `hd' : μ_L⁻¹ ≫ (a ⊗ s) ≫ θ₃ = L(θ₃) ≫ a'`;
  - `θ₃` is an isomorphism (`hθ`).

  Then
  `L(tensorTwist … g) ≫ μ_L⁻¹ ≫ (t_a ⊗ s) = t_{a₀} ≫ tensorTwist … g`,
  where `t_a`, `t_{a₀}` are the maps `L(Z X) ⟶ Z X`, `L(Z X₀) ⟶ Z X₀`
  transported from `a`, `a₀` by `H.transportHom` and `μ_L` is the tensorator
  of `L`.
* `tensorComparison_hom₃_naturality θ p q`: for `p : X ⟶ X'`, `q : Y ⟶ Y'`,
  `(T(p)₃ ⊗ Λ(q)) ≫ θ₃(X', Y') = θ₃(X, Y) ≫ T(p ⊗ q)₃`.
* `isIso_tensorComparison_hom₃ e₁ e₂ θ X Y m₁ m₂ h₁ h₂`: if the first two
  components of `θ` at `(X, Y)` are identified through `e₁`, `e₂` with
  isomorphisms `m₁ : F' X ⊗ Λ(Y) ≅ F'(X ⊗ Y)` and
  `m₂ : G' X ⊗ Λ(Y) ≅ G'(X ⊗ Y)`, then `θ₃(X, Y)` is an isomorphism.
* Four identities in an arbitrary category, used to combine exchange
  identities on third vertices: `comp_comp_eq_comp_comp_of_eq_of_eq`
  (`a ≫ x = w ≫ y` and `y ≫ z = v ≫ t` give `a ≫ x ≫ z = (w ≫ v) ≫ t`),
  `inv_comp_inv_comp_eq_comp_inv` (inverting the isomorphisms in
  `μ₁ ≫ μ₂ ≫ c = c' ≫ μ₃`), `map_hom₃_comp_map_hom₃_eq` (an equation
  `f ≫ g = f' ≫ g'` gives the equation of the third components of `T.map`)
  and, in a monoidal category, `inv_comp_tensorHom_comp_eq_of_exchange`
  (from `μ ≫ Ld ≫ x = (e ⊗ p) ≫ d' ≫ m`, `m ≫ m' = 𝟙` and
  `(n ⊗ c) ≫ d = d' ≫ k`, it gives
  `μ⁻¹ ≫ ((e ≫ n) ⊗ (p ≫ c)) ≫ d = Ld ≫ x ≫ m' ≫ k`).

This is an internal construction. In the Library's application to strict
charts (module `Langlands.Correspondence.Laumon.VanishingBaseLineGaloisTwist`),
`L` is the derived pullback along the automorphism of the strict special fibre
induced by a Galois automorphism, `s` is the action on `Li^* W`, and the maps
`a` are the arithmetic actions on the cones of specialization, so that
`tensorTwist_intertwining` says that the twist of vanishing cycles by `Li^* W`
commutes with the arithmetic actions. SGA 7 XIII (2.1.2.4), printed p. 100,
gives the specialization triangle whose cones are twisted here; the
compatibility of the twist with the arithmetic actions is not stated there and
is derived here from the functorial cone tensor comparison and its
compatibility with exchange.

## Proof

`tensorTwist_intertwining`: the hypothesis `hd'` is rewritten as the
intertwining of `a'` with `tensorRightIntertwining L (Λ Y) s` followed by
`- ⊗ Λ Y` of `a`, through the third component of `tensorTriangleApp θ X Y`
(unfold `tensorRightIntertwining_app` and `tensorHom_def'`). The lemma
`FunctorialCone.ofTriangleFunctorTwist_intertwining` (module
`FunctorialConeTwistIntertwining`) for `E = - ⊗ Λ(Y)` and
`η = tensorRightIntertwining L (Λ Y) s` then gives the statement after
unfolding `tensorRightIntertwining_app` and `tensorHom_def'` again.

`tensorComparison_hom₃_naturality`: the naturality of `θ` in the first
variable at `p` (`NatTrans.naturality_app`) and of `θ.app X'` in the second
variable at `q`, on third components (`Pretriangulated.comp_hom₃`), combined
through `tensorHom_def`.

`isIso_tensorComparison_hom₃`: `h₁` and `h₂` exhibit the first two
components as composites of isomorphisms, and the five lemma for morphisms of
distinguished triangles (`isIso₃_of_isIso₁₂`) applies, the source being the
image of a derived cone triangle under the triangulated functor `- ⊗ Λ(Y)`
(`Functor.map_distinguished`) and the target a derived cone triangle
(`DerivedCone.derivedConeTriangle_distinguished`).

The four identities are proved by rewriting with associativity,
`Iso.inv_comp_eq`, `Functor.map_comp`, `Pretriangulated.comp_hom₃` and
`tensorHom_comp_tensorHom`.
