# The unit law for the tensor comparison of the cone of a whiskered unit

Let `𝒜`, `𝒢`, `𝒮` be Grothendieck abelian closed braided monoidal
categories whose tensor products are additive in each variable. Assume that
`𝒜` and `𝒮` have derived categories `D(𝒜)`, `D(𝒮)` and functorial flat
resolutions, which give the derived tensor products used by both derived unit
laws below. Let
`j : 𝒜 ⥤ 𝒢` and `r : 𝒢 ⥤ 𝒜` be additive with `adj : j ⊣ r`, and
`i : 𝒜 ⥤ 𝒮` additive. Assume `j` is strong monoidal on complexes, and `i` is
lax monoidal on complexes with invertible unit comparison
`ε_i : 𝟙 ⟶ i(𝟙)`. Module `Langlands.CategoryTheory.DerivedUnitConeTensor`
gives a tensor comparison
`unitConeTensorHom adj αi : T(X) ⊗ Li(Y) ⟶ T(X ⊗ Y)` for the derived cone
triangles `T` of the whiskered unit `i ⟶ i r j`. It is built from an
identification `αi : Qh ⋙ Li ≅ i ⋙ Qh` of a functor
`Li : D(𝒜) ⥤ D(𝒮)` with `i` on the homotopy category, and from the
chain-level data `unitChainTensorData adj`.

General lemmas on monoidal functors and isomorphisms:

* `μ_comp_map_rightUnitor_hom`: for a lax monoidal functor `F` with invertible
  `ε`, `μ_F(K, 𝟙) ≫ F(ρ_K) = (F K ◁ ε⁻¹) ≫ ρ_{F K}`.
* `comp_comp_eq_of_comp_eq`, `map_comp_comp_eq_comp_of_eq_id`,
  `trans_mapIso_trans_hom_of_hom_eq_id`: rewriting lemmas for composites (see
  the docstrings). They are applied by `exact` where two sides differ only
  up to unfolding, so that no rewriting inside dependent types is needed.

Unit laws:

* `unitChainB_comp_map_rightUnitor K`: the chain-level comparison
  `unitChainB adj K 𝟙` (the tensorator of `i`, then `i` of the projection
  morphism of `j ⊣ r` on complexes and of `r` of the tensorator of `j`),
  followed by the image of `ρ_K`, is `(i r j K ◁ ε_i⁻¹) ≫ ρ`.
* `kFlat_tensorUnit`: the unit complex of `𝒜` is K-flat.
* `unitConeTensorHom_unit_hom₃`: if the unit complex is K-flat and
  `υ : Li(𝟙) ⟶ 𝟙` satisfies
  `Li(ε_Q) ≫ eApp(𝟙) ≫ Q(ε_i⁻¹) = υ ≫ ε_Q`, then the third component of
  `unitConeTensorHom adj αi` at `(X, 𝟙)`, followed by the map of cone
  triangles of `ρ_X`, is `(T(X)₃ ◁ υ) ≫ ρ`. Here `eApp(𝟙)` is the
  identification of `Li` with `i` at the unit complex coming from `αi`.
* `ε_Q_eq_id`: the unit comparison of the localization functor
  `Q : C(𝒜) ⥤ D(𝒜)` is the identity.
* `unitConeTensorHom_unit_hom₃_of_eq`: the same unit law for
  `υ = αi(π𝒜 𝟙) ≫ Qh(π𝒮(ε_i⁻¹))`, where `π𝒜` and `π𝒮` are the quotient
  functors from complexes to the homotopy categories. This is the component of
  `αi` at the image of the unit complex in the homotopy category, followed by
  the image under `Qh` of the class of the inverse unit comparison `ε_i⁻¹` of
  `i` on complexes.

## Proof

`μ_comp_map_rightUnitor_hom` rewrites the right unitor by the lax right
unitality of `F` and precomposes with `F(K) ◁ ε⁻¹`; the adjacent composite
`ε⁻¹ ≫ ε = 𝟙_{F(𝟙)}` cancels. `unitChainB_comp_map_rightUnitor` combines three unit laws: this
lemma for `j` at `K`, the unit law of the projection morphism of the adjunction
`adj` on complexes (`Adjunction.projectionMorphism_unit`), and this lemma for
`i` at `r j K`. Pasting them with `comp_comp_eq_of_comp_eq` gives the result.

`kFlat_tensorUnit`: the unit complex is the unit of `𝒜` in degree `0`, and a
complex concentrated in one degree is K-flat if and only if the object is flat
(`CochainComplex.kFlat_single_obj_iff_flat`). The unit is flat because it is
isomorphic to a tensor product with the unit
(`ObjectProperty.flat_of_tensorIso` for the left unitor).

`unitConeTensorHom_unit_hom₃` is `derivedConeTensorHom_unit_hom₃` (module
`Langlands.CategoryTheory.DerivedConeTensorUnit`). The data are
`unitChainTensorData adj` and `u = ε_i⁻¹`; the unit laws of its two
tensorators are `μ_comp_map_rightUnitor_hom` for `i` and
`unitChainB_comp_map_rightUnitor`.

`ε_Q_eq_id` unfolds `ε_Q` as `ε_{Qh}` followed by `Qh(𝟙)` and identities, and
`ε_{Qh}` is the identity by definition.

`unitConeTensorHom_unit_hom₃_of_eq` applies `unitConeTensorHom_unit_hom₃` with
`kFlat_tensorUnit`. The hypothesis on `υ` follows from
`map_comp_comp_eq_comp_of_eq_id` and `ε_Q_eq_id`, the hypothesis `υ = …`,
and the fact that the identification `eApp(𝟙)` unfolds to `αi(𝟙)` between
identities.
