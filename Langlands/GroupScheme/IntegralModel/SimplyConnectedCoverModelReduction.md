# The reductive model of the simply connected derived cover, from the relative cover

This module proves `Langlands.GroupScheme.ReductiveModelSimplyConnectedCoverStatement`
from `Langlands.GroupScheme.AffineSimplyConnectedCentralCoverStatement`, the
existence of simply connected central covers of semisimple group schemes over
an affine base (Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2(i),
p. 235). Only the base \(\operatorname{Spec} \mathcal O_F\) is used.

## Declarations

- `Langlands.GroupScheme.IsDerivedSubgroup.comp_iso_via_comap`: if `d : D ⟶ G` exhibits
  the scheme-theoretic derived subgroup of `G` (`IsDerivedSubgroup d`) and
  `e : G ≅ G'` is an isomorphism of group schemes over any base, then
  `d ≫ e.hom` exhibits the derived subgroup of `G'`.
- `Langlands.GroupScheme.reductiveModelSimplyConnectedCover_of_affineSimplyConnectedCentralCover`:
  `AffineSimplyConnectedCentralCoverStatement.{u} →
  ReductiveModelSimplyConnectedCoverStatement.{u}`.

## Mathematical content

Let `F` be a nonarchimedean local field with valuation ring \(\mathcal O_F\),
`M` an integral model over \(\mathcal O_F\) of `G` with `M.group` reductive,
and `d : D ⟶ G`, `π : C ⟶ D` the derived subgroup of `G` and a simply
connected central cover of it. Write \(\eta\) for
`Spec.algebraMap 𝒪[F] F : Spec F ⟶ Spec 𝒪[F]`.

1. *Derived group of the model.* The theorem `relativeDerivedGroup` gives a
   closed normal subgroup `j : 𝒟 ⟶ M.group` with `𝒟` reductive with
   semisimple geometric fibres, together with a torus quotient
   `q : M.group ⟶ Q` whose kernel is the range of `j` (Conrad, Theorem
   5.3.1). By `isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient`, the
   generic fibre of `j` is the derived subgroup of the generic fibre of
   `M.group`. By `IsDerivedSubgroup.comp_iso_via_comap` it stays one after composing
   with `M.genericIso`. The canonical comparison `IsDerivedSubgroup.iso` then
   gives `eD : D ≅ 𝒟_η` with `eD.inv ≫ d = j_η ≫ M.genericIso.hom`.
2. *Relative cover.* The hypothesis, applied with `A = 𝒪[F]`, gives a
   reductive `𝒞` over \(\mathcal O_F\) with simply connected geometric fibres and a central
   isogeny `p : 𝒞 ⟶ 𝒟`.
3. *Generic fibre of the cover.* `𝒞_η` is simply connected
   (`fieldSimplyConnected_iff_geometricFiber`). `p_η ≫ eD.inv : 𝒞_η ⟶ D` is
   a central isogeny (`IsCentralIsogeny.baseChange`,
   `IsCentralIsogeny.comp_iso`). With `simplyConnectedCentralCoverUniversalProperty`
   it is a simply connected cover of `D`. The uniqueness of simply connected
   covers over a field (`IsSimplyConnectedCover.iso`) gives
   `eC : C ≅ 𝒞_η` with `eC.hom ≫ p_η ≫ eD.inv = π`.
4. *The model.* `N` is the integral model with group `𝒞` and generic
   isomorphism `eC.symm`. It is affine, flat and of finite type because `𝒞`
   is reductive (smooth and affine), and `N.group` is reductive.
   `p ≫ j : 𝒞 ⟶ M.group` is a model homomorphism extending `π ≫ d`. Its
   compatibility with the generic isomorphisms follows from the identities in
   steps 1 and 3.
5. *Integral points.* `p` is finite (a central isogeny) and `j` is a closed
   immersion, so `p ≫ j` is finite, hence universally closed.
   `IntegralModel.Hom.comap_integralPoints_of_universallyClosed`
   (module `Langlands.GroupScheme.IntegralModel.ValuativeIntegralPoints`) gives
   `M.integralPoints.comap (rationalPoints.map (π ≫ d)) = N.integralPoints`.
   It uses the valuative criterion for the valuation ring
   \(\mathcal O_F\).

`IsDerivedSubgroup.comp_iso_via_comap` is proved from `derivedSubgroup_comap_iso`
(`(derivedSubgroup H).comap φ.hom = derivedSubgroup G` for `φ : G ≅ H`)
applied to `e.symm`, and a pointwise comparison of the range of `d ≫ e.hom`
with the preimage of the range of `d` under `e.inv`. Closedness is
`IsClosedSubgroup.comp_iso`.
