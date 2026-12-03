# Restricting pullback transformations along a square

Let `S₁ : C₁ ⥤ D₁` and `S₂ : C₂ ⥤ D₂` be functors, and let `P₁` and `P₂` map `D₁` and `D₂` into a common category. Given `d : P₁ ⟶ F ⋙ P₂` and a comparison `s : S₁ ⋙ F ⟶ f ⋙ S₂`, `restrictPullback d s` maps `S₁ ⋙ P₁` to `f ⋙ S₂ ⋙ P₂`. Its component at `A` is `d.app (S₁.obj A) ≫ P₂.map (s.app A)`.

`restrictPullback_id` derives an identity at `A` from the identity for `d` at `S₁.obj A` and compatibility of the comparison with the two identity maps. Functoriality combines the two images under `P₁`. For two successive squares, `restrictPullback_comp` moves the comparison for the first square across the second transformation by naturality. It combines the images under the last functor and applies the supplied component laws for the comparisons and transformations.

`composite_eq_of_app` upgrades the component law for three pullback transformations to an equality of natural transformations by extensionality. These are formal consequences of the category and functor laws and apply, in particular, to restriction of derived pullbacks along the degree-zero singleton functors.
