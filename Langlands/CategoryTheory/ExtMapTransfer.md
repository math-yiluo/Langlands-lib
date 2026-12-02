# Transfer of bijectivity on `Ext` groups along commuting exact functors

The module `Langlands.CategoryTheory.ExtMapTransfer` compares the maps that two
exact functors induce on Mathlib's `Abelian.Ext` groups (`Ext.mapExactFunctor`)
when they are related by two further exact functors. It is internal and asserts
no result from the literature. It is used twice in the proof of
`SmoothProperModelInertiaStatement`: for the coefficient universe lift
([LiftExt](../Cohomology/EtaleSmoothProperInertia/LiftExt.md)) and for
forgetting module structures
([RingChangeExt](../Cohomology/EtaleSmoothProperInertia/RingChangeExt.md)).

## Results

- `bijective_comp_mk₀` and `bijective_mk₀_comp`: composing with the class
  `Ext.mk₀ f` of an isomorphism `f`, on the right or on the left, is bijective on
  `Ext`. These maps are the underlying maps of the additive equivalences
  `Ext.postcompAddEquiv` and `Ext.precompAddEquiv` of weil-conjectures (module
  `WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic`), applied
  to the isomorphism `asIso f`, and the proofs take their bijectivity.
- `bijective_mapExactFunctor_iff_of_iso_right` and
  `bijective_mapExactFunctor_iff_of_iso_left`: for an exact `H`, bijectivity of
  `H` on `Ext^n(X, Y)` is unchanged when `Y` or `X` is replaced by an isomorphic
  object, by naturality of `Ext.mapExactFunctor` with respect to `Ext.mk₀`.
- `bijective_mapExactFunctor_iff_of_comm` (transfer along a commuting square).
  Let `P : A ⥤ B`, `P' : A' ⥤ B'`, `H : A ⥤ A'`, `H' : B ⥤ B'` be exact,
  `θ : P ⋙ H' ⟶ H ⋙ P'` natural with `θ_Y` invertible, and `u : U ⟶ P X₀`.
  Here and below, composition of `Ext` classes (`Ext.comp`) is written in
  diagram order with `≫`, and a morphism stands for its degree-zero class
  `Ext.mk₀`. Suppose that

  - `e ↦ u ≫ P(e)` is bijective from `Ext^n(X₀, Y)` to `Ext^n(U, P Y)`, and
  - `e ↦ H'(u) ≫ θ_{X₀} ≫ P'(e)` is bijective from `Ext^n(H X₀, H Y)` to
    `Ext^n(H' U, P' H Y)`.

  Then `H` is bijective on `Ext^n(X₀, Y)` exactly when `H'` is bijective on
  `Ext^n(U, P Y)`.

  Proof: for `e ∈ Ext^n(X₀, Y)`,

  `H'(u) ≫ θ_{X₀} ≫ P'(H(e)) = H'(u ≫ P(e)) ≫ θ_Y`.

  This follows from Mathlib's `Ext.mapExactFunctor_comp_mk₀_natTransApp`
  (naturality of `θ` on `Ext`), `Ext.comp_mapExactFunctor` and
  `Ext.mapExactFunctor_comp`. Both composites
  `Ext^n(X₀, Y) ⟶ Ext^n(H' U, P' H Y)` therefore agree. One is the second
  bijection after `H`; the other is `H'` between the first bijection and
  composition with the invertible `θ_Y`. So `H` is bijective if and only if `H'`
  is.
