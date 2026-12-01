# The minimal congruent rational Moy–Prasad family

Module `Langlands.Geometry.Building.KPMinimalCongruentRationalFamily`.
All declarations are in namespace `Langlands.Geometry.Building.ParahoricBuildingData`, at an
arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field and `K = UnramifiedClosure F`. `P : ParahoricBuildingData G`
consists of building data over `F` with maximal split torus `S`, centralizer `j : Z → G` of `S`,
and apartment points `y`. Write `ι = rationalExtend F K G : G(F) → G(K)`. For a special-torus
lift `LG : t.ApartmentLift` of the building of `G` (module `KPUnramifiedApartmentLift`), and
`G(K)ᵐᶜ_{x,r}` the minimal congruent Moy–Prasad groups of `LG.buildingData` (built from the
minimal congruent torus filtration of its centralizer torus), let

`Q y r = ι⁻¹(G(K)ᵐᶜ_{LG.e y, r})`, that is, `G(F) ∩ G(K)ᵐᶜ_{LG.e y, r}`.

`Z(F)_r = P.minimalCongruentCentralizerPoints r` is the subgroup of KP §9.8 for the minimal
congruent torus filtration (module `KPMinimalCongruentCentralizer`). When its order properties
`h : P.MinimalCongruentCentralizerOrder` hold, `P.minimalCongruentCentralizerFiltration h` is
the corresponding centralizer filtration.

## Main results

- `CentralizerFiltration.ext_filtration`: two centralizer filtrations with the same family of
  subgroups are equal.
- `UnramifiedComparisonTorus.ApartmentLift.isRationalMoyPrasadFamily_minimalCongruent`: if `P`
  satisfies the apartment axioms and `h : P.MinimalCongruentCentralizerOrder`, then `Q` is a
  rational Moy–Prasad family, `P.IsRationalMoyPrasadFamily Q`.
- `UnramifiedComparisonTorus.ApartmentLift.centralizerFiltration_minimalCongruent_eq`: the
  centralizer filtration `r ↦ j⁻¹(Q x₀ r)` of this family, at any base point `x₀`, is
  `P.minimalCongruentCentralizerFiltration h`.
- `exists_rationalMoyPrasadFamily_minimalCongruent`: under the same hypotheses there are a
  rational Moy–Prasad family `Q` and a base point `x₀` whose centralizer filtration is
  `P.minimalCongruentCentralizerFiltration h`.

The module `KPRationalMoyPrasadFamily` proves that the centralizer filtration of a rational
Moy–Prasad family satisfies the filtration axioms (`satisfiesFiltrationAxioms`) and is double-root
commutator friendly (`isDoubleRootCommutatorFriendly`). Together with the last result this gives
these properties for `Z(F)_r`. This is the route of KP Lemma 9.8.1 and Proposition 9.8.3,
which derive the properties of `Z(F)_r` from those of the groups over `K`.

## Proofs

The family `Q` is checked field by field, following
`isRationalMoyPrasadFamily_of_unramifiedComparison` (module `KPUnramifiedMoyPrasadComparison`),
which does the same for the standard groups `G(K)_{x,r}`. Two inputs are used throughout:

- **The root comparison.** For each relative root `a` of `(G, S)`, `unramifiedComparisonRootField`
  gives a closed set `Ψ` of relative roots of `(G_K, T_K)` in an open half-space `⟨·, ν⟩ > 0`,
  with the fields of `IsUnramifiedRootComparison`. These are
  `ι(U_a(F)) ⊆ U_Ψ(K)`, `ι(U_{-a}(F)) ⊆ U_{Φ⁻(ν)}(K)`, `ι(j(Z(F))) ⊆ M_ν(K)`,
  `ι(U_{a,y,s}) ⊆ U_{Ψ,LG.e y,s}`, and descent of the filtration from `U_{Ψ,LG.e y,t}` to
  `U_{a,y,t} U_{2a,y,t}`.
- **The `Z`-parts.** `j⁻¹(Q y r) = Z(F)_r` for all `y` and `r`
  (`comap_centralizer_minimalCongruentMoyPrasad_eq`, module `KPCentralizerLeviLift`).

The fields:

- *Antitone*: `moyPrasadWith_antitone` with `minimalCongruentTorusFiltration_antitone`.
- *`U_{b,y,s} ⊆ Q y s`*: `ι(U_{b,y,s}) ⊆ U_{Ψ,LG.e y,s}` by the root comparison, and every
  `U_{c,LG.e y,s}` lies in `G(K)ᵐᶜ_{LG.e y,s}` (`filtration_le_moyPrasadWith`).
- *Commutators*: `minimalCongruentMoyPrasad_commutator_le` (module
  `KPMinimalCongruentLocalProperties`), pulled back along the homomorphism `ι`.
- *Conjugation by `N(F)`*: `LG.normalizer` gives `[LG.e (n y)] = ι(n) · [LG.e y]` in the reduced
  building, and `minimalCongruentMoyPrasad_map_conj` (module
  `KPMinimalCongruentLocalProperties`) gives
  `ι(n) G(K)ᵐᶜ_{LG.e y,r} ι(n)⁻¹ = G(K)ᵐᶜ_{LG.e (n y),r}`.
- *Iwahori factorization*: if `v' j(z) v ∈ Q y t` with `t > 0`, `v' ∈ U_{-a}(F)` and
  `v ∈ U_a(F)`, then `ι(v') ∈ U_{Φ⁻(ν)}`, `ι(j(z)) ∈ M_ν(K)` and
  `ι(v) ∈ U_Ψ ⊆ U_{Φ⁺(ν)}`. `minimalCongruentMoyPrasad_iwahoriFactorization` (module
  `KPMinimalCongruentMoyPrasadLevi`) gives `ι(j(z)) ∈ G(K)ᵐᶜ_{LG.e y,t}`.
- *`Z`-parts independent of `y`, depth zero, separation*: from `j⁻¹(Q y r) = Z(F)_r`, with
  `minimalCongruentCentralizerPoints_zero` (`Z(F)_0 = Z(F)^0`) and the second component of `h`
  (`⨅ r, Z(F)_r = ⊥`).
- *`U_a(F) ∩ Q y t ⊆ U_{a,y,t} U_{2a,y,t}`*: for `g` in the left side, `ι(g)` lies in
  `U_Ψ ⊓ G(K)ᵐᶜ_{LG.e y,t}`, which is `U_{Ψ,LG.e y,t}` by
  `minimalCongruentMoyPrasad_rootIntersection` (module `KPMinimalCongruentMoyPrasadLevi`). The
  descent field of the root comparison concludes.
- *Openness*: `j⁻¹(Q y r) = Z(F)_r`, which is open by `minimalCongruentCentralizerOpen`
  (module `KPMinimalCongruentCentralizerOpenProof`).

**The centralizer filtration** (`centralizerFiltration_minimalCongruent_eq`). Both filtrations
have the subgroups `Z(F)_r` (`comap_centralizer_minimalCongruentMoyPrasad_eq`), so they are
equal by `CentralizerFiltration.ext_filtration`.

**Existence** (`exists_rationalMoyPrasadFamily_minimalCongruent`). `exists_unramifiedApartmentLift`
with `specialTorusExistence` and `unramifiedValuationDescent` gives a special-torus lift `LG` of
the building of `G`. The apartment of `P` is nonempty, which gives a base point.
