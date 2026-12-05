# Derived tensorators computed on complexes

Let `𝒜` and `𝒮` be Grothendieck abelian categories with closed braided
monoidal structures whose tensor products are additive in each variable, with
derived categories and functorial flat resolutions, so that their derived
categories carry the derived tensor product
(`DerivedCategory.instMonoidalCategory`). Let `F : 𝒜 ⥤ 𝒮` be an additive
monoidal functor whose underlying functor preserves the coproducts that form
tensor products of complexes, and let `LF : D(𝒜) ⥤ D(𝒮)` be a functor with
an isomorphism `α : Qh ⋙ LF ≅ F.mapHomotopyCategory ⋙ Qh`, that is, `LF` is
computed by `F` on the homotopy category. For the total left derived functor
`LF` of an exact functor `F`, the left-derived counit
`Qh ⋙ LF ⟶ F.mapHomotopyCategory ⋙ Qh` is invertible, and `α` is the
isomorphism whose forward map is this counit (`asIso` of
`leftDerivedFunctorCounit`); the motivating case is the derived pullback of
sheaves of modules along a morphism of schemes. The module `Langlands.CategoryTheory.DerivedFunctorOnComplexes`
defines the isomorphisms `DerivedCone.objQIso F LF α K : LF (Q K) ≅ Q (F K)`
for complexes `K`.

## Main result

`objQIso_tensor_of_laxSquare`: assume that `LF` is monoidal and that its
comonoidal structure agrees with the one of `F` on the homotopy category,
that is, for objects `a` and `b` of the homotopy category of `𝒜`,

`δ_LF (Qh a, Qh b) ≫ (α_a ⊗ α_b) ≫ μ_Qh (F a, F b) = LF (μ_Qh (a, b)) ≫ α_{a ⊗ b} ≫ Qh (δ_F (a, b))`,

where `δ` denotes the comonoidal structure maps. This is the form in which
weil-conjectures states the monoidality of the derived pullback
(`leftDerivedUpperStarTensor_laxSquare`). Then for complexes `A` and `B`,

`(objQIso A ⊗ objQIso B) ≫ μ_Q (F A, F B) ≫ Q (μ_F (A, B)) = μ_LF (Q A, Q B) ≫ LF (μ_Q (A, B)) ≫ objQIso (A ⊗ B)`,

with `μ_F` the tensorator of `F` on complexes. In words, the tensorator of
`LF` is computed by the tensorator of `F` on complexes. This is the
hypothesis `hi` (and `hj`) of the module
`Langlands.CategoryTheory.DerivedUnitConeTensor`.

## Proof

The isomorphism `objQIso K` is the component of `α` at the image of `K` in
the homotopy category (`objQIso_hom_eq_app`: the two quotient isomorphisms
in its definition are identities), and the tensorator of `Q` is the
tensorator of `Qh` at the images in the homotopy category (`μ_Q_eq_μ_Qh`:
`Q.LaxMonoidal` is transported from `Qh` along an isomorphism whose
components are identities). After these rewritings the identity follows from
the hypothesis at `(a, b) = (A, B)`, the identity `μ_LF ≫ δ_LF = 𝟙` of the
monoidal functor `LF`, and the identity `Qh (δ_F (A, B)) ≫ Q (μ_F (A, B)) = 𝟙`.
The latter holds because the comonoidal structure of `F` on the homotopy
category is the image of the one on complexes, `δ_F ≫ μ_F = 𝟙` for the
monoidal functor `F` on complexes, and `Qh` after the quotient functor is
`Q` on morphisms (`Qh_map_quotient_map`).

## Declarations

* `Qh_map_quotient_map`: `Qh` of the image of a morphism of complexes in the
  homotopy category is its image under `Q`.
* `μ_Q_eq_μ_Qh`: the tensorator of `Q` at two complexes is the tensorator of
  `Qh` at their images in the homotopy category.
* `objQIso_hom_eq_app`: `objQIso F LF α K` is the component of `α` at the
  image of `K`.
* `objQIso_tensor_of_laxSquare`: the main result above.
