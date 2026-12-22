# Derived subgroups under an inner twisting

Supporting lemmas for `Langlands.Stabilization.Elliptic.FirstObstructionStatement`
(Kottwitz 1986, §6.2): `ψ` respects derived groups, so the part of the maximal torus inside
the derived group is the simply connected torus.

- `LocalGroupIso.overBaseIso`, `overBaseIso_hom_comp`: a test object `Z` with `a : Z ⟶ U` is
  isomorphic to the base change along `U` of `a.left`.
- `exists_comp_eq_iff_of_iso`, `exists_comp_eq_iff`: if a local isomorphism `e : G ≅ H` over
  `U` carries the base change of a subgroup `D ⟶ G` onto that of `E ⟶ H` (as ranges), then a
  `Z`-point `w` of `G` factors through `D` iff `e_a(w)` factors through `E`.
- `exists_comp_eq_iff_of_isDerivedSubgroup`: over a field, the hypothesis holds for derived
  subgroups of affine groups, by the compatibility of derived subgroups with field base change
  (`derivedSubgroup_baseChange_eq_of_field`) and with isomorphisms
  (`derivedSubgroup_comap_iso`).
- `RegularDatum.exists_derived_iff`: on every test scheme over `F̄`, `w` is a point of the
  derived group of `G₀` iff `ψ_a(w)` is a point of the image of `d`.
- `RegularDatum.exists_scTorus`, `exists_derived_of_scTorus`: a point of the image of `d` lying
  in `ψ` of the maximal torus comes from the simply connected torus
  `T₁ = T₀ ×_{G₀} D₀`, and conversely.
