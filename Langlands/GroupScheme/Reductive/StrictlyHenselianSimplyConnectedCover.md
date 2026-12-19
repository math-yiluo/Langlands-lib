# Simply connected central covers over strictly Henselian local rings

This module proves the existence of a simply connected central cover of a semisimple
reductive group scheme (Brian Conrad, *Reductive group schemes*, in *Autour des schémas en
groupes*, Panoramas et Synthèses 42–43 (2014), Exercise 6.5.2(i)) when the base is the
spectrum of a strictly Henselian local ring. Over such a base every reductive group is split
(an étale neighbourhood of the closed point has a section), so the split case proved in
`Langlands.GroupScheme.Reductive.PinnedSimplyConnectedCover` applies.

## Main result

`exists_simplyConnectedCentralCover_of_strictlyHenselian`: let `A` be a Henselian local ring
whose residue field is separably closed, and let `G` be a reductive group scheme over
`Spec A` whose geometric fibres are all semisimple. Then there are a group scheme `C` over
`Spec A` and a morphism `π : C ⟶ G` such that `C` is reductive, every geometric fibre of `C`
is simply connected (`IsFibrewiseSimplyConnected C`), and `π` is a central isogeny
(`IsCentralIsogeny π`).

## Auxiliary results

- `StrictlyHenselianSimplyConnectedCover.surjective_of_etale_of_closedPoint`: an étale
  morphism `f : X ⟶ Spec A` to the spectrum of a local ring whose image contains the closed
  point is surjective. Étale morphisms are flat and locally of finite presentation, hence
  open maps (`Scheme.Hom.isOpenMap`), and every point of `Spec A` specializes to the closed
  point (`IsLocalRing.specializes_closedPoint`), so an open set containing the closed point
  is everything.
- `StrictlyHenselianSimplyConnectedCover.sectionIso`: for a pinned affine étale chart `K` of
  a group `G` over `S` (`AffinePinnedChart`: an affine pinned model `K.model`, an étale map
  `K.map : K.model.base ⟶ S`, and an isomorphism of the base change of `G` along `K.map`
  with the model group) and a section `b : S ⟶ K.model.base` of `K.map`, the base change of
  the model group along `b` is isomorphic to `G`. It is the composite of the base change of
  the chart isomorphism, the comparison of successive base changes with base change along
  `b ≫ K.map = 𝟙 S`, and the identity comparison.

## Proof of the main result

1. *A chart through the closed point.* `AffinePinnedChart.exists_over` gives a pinned affine
   étale chart `K` of `G` with a point `x` over the closed point of `Spec A`. By
   `surjective_of_etale_of_closedPoint`, the chart map is surjective.
2. *A section.* The chart map is smooth and surjective, so it has a section `b` over the
   strictly Henselian base (`HenselianParabolicCovering.nonempty_ringPoint_of_smooth`).
3. *The pinned model over `A`.* The section is `Spec` of a ring map from the coordinate ring
   of the chart to `A`, which makes `A` an algebra over it with `algebraBaseMap = b`. The
   scalar extension `N = K.model.scalarExtension A` is a pinned affine model over `Spec A`
   whose group is the base change of the model group along `b`, hence isomorphic to `G` by
   `sectionIso`.
4. *The cover.* Semisimplicity of geometric fibres passes along this isomorphism
   (`IsSemisimple.of_iso`), so `AffinePinnedModel.exists_simplyConnectedCentralCover` gives a
   reductive, fibrewise simply connected `C` with a central isogeny `π : C ⟶ N.group`. Its
   composite with the isomorphism `N.group ≅ G` is a central isogeny onto `G`
   (`IsCentralIsogeny.comp_iso`).
