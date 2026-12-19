# The preimage `R_sc` of a Levi subgroup is a split-torus centralizer in the cover

The module `Langlands.Endoscopy.Weighted.CoverLeviTorusCentral` proves facts on
`CL : CoverLevi FLv` (module
[SimplyConnectedLevi](SimplyConnectedLevi.md)): maps `D_sc → D_der → D`
(`CL.π`, `CL.d`) exhibiting `D_sc = CL.cover` as the simply connected cover of
the derived group of the connected centralizer `D = P.D`, and the preimages
`L_sc = CL.levi ⊇ R_sc = CL.small` of the Levi subgroups `L_Q ⊇ R`. The results
are in the namespace `Langlands.Endoscopy.Weighted.CoverLevi`. They are used by
[CoverLeviTorusProof](CoverLeviTorusProof.md).

## Declarations

- `mono_d`: `CL.d` is a monomorphism, since the derived subgroup is a closed
  immersion (`CL.isCover.isDerivedSubgroup`).
- `exists_centralFppfCover`: there are a commutative group scheme `Z` and a
  central `iZ : Z ⟶ D` such that the central product `Z × D_der → D`
  (`centralProduct iZ CL.d`) is a central fppf cover. The Library's
  `reductiveCentralDerivedProduct` gives a central torus `Z` and a derived
  subgroup `d₀ : D₀ ⟶ D` with `Z × D₀ → D` an epimorphism. Since `d₀` and `CL.d`
  represent the same subgroup functor, they differ by an isomorphism
  `D₀ ≅ D_der`. The epimorphism therefore transfers to `Z × D_der → D`, and
  `isCentralFppfCover_centralProduct` concludes.
- `comp_eq`: `R_sc → L_sc → D_sc → D_der → D` equals `R_sc → R → D`, by the
  commutativity conditions `CL.comm`, `CL.commR` and `FLv.inLevi`.
- `exists_cocharacter_torusCentralizer`: `R_sc` (through `CL.rIncl ≫ CL.incl`)
  is the centralizer in `D_sc` of a cocharacter `Ψ : 𝔾_m ⟶ D_sc`.
- `exists_splitComponent_torusCentralizer`: `R_sc` is connected reductive,
  `R_sc → D_sc` is a closed subgroup, and `R_sc` has a split component
  `k : A ⟶ R_sc` (its maximal central split torus, `IsSplitComponent k`) whose
  centralizer in `L_sc` (through `k ≫ CL.rIncl`) is represented by
  `CL.rIncl`.
- `isCentral_comp_πR`: if `k : A ⟶ R_sc` is central, so is its image
  `k ≫ CL.πR` in `R`.

## Proofs

**Cocharacter.** `V.torus` is a split torus whose centralizer in `D` (through
`V.f` and `i₀`) is `R`. The Library's `centralizingCocharacter` and
`centralizingCocharacter_spec` give a cocharacter `χ` of `D` with the same
centralizer. Since `Z × D_der → D` is a central fppf cover and
`π : D_sc → D_der` a central isogeny, `exists_cover_cocharacter` (module
`SimplyConnected.CoverPreimageCentralizer`) gives `Ψ : 𝔾_m ⟶ D_sc` whose image
`Ψ ≫ π ≫ d` has the centralizer of `χ`. Centralizers pull back along the
central isogeny (`IsCentralIsogeny.torusCentralizer_comap`) and along the
monomorphism `d` (`torusCentralizer_comp_comap_of_mono`). Hence the centralizer
of `Ψ` is the preimage of `R` in `D_sc`, which `CL.preimageR` represents by
`R_sc`.

**Split component.** By `torusCentralizer_gm_eq_dynamicCentralizer` the
centralizer of `Ψ` is its dynamic centralizer. The cover is connected reductive
(it is semisimple). Then
`Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer` and
`dynamicCentralizerReductive` show that `R_sc` is a closed, connected reductive
subgroup. `splitComponentStatement` gives its split component `k`. By
`IsSplitComponent.exists_cocharacter_factor_of_dynamicCentralizer`, `Ψ` factors
through `k` as a cocharacter `ν` of `A`. So the centralizer of `k` in `D_sc` is
contained in that of `ν ≫ k`, which is `R_sc`
(`torusCentralizer_le_dynamicCentralizer`). Conversely `k` is central in
`R_sc`, so `R_sc` centralizes `k`. Hence the centralizer of `k` in `D_sc` is
`R_sc`. Its preimage under the monomorphism `L_sc → D_sc` is the centralizer of
`k` in `L_sc`. Since `R_sc → D_sc` factors through `L_sc`,
`SubgroupFunctor.IsRepresentedBy.comap_of_comp` shows that this preimage is
represented by `CL.rIncl`.

**Centrality in `R`.** `Z` centralizes the torus of `R`, so `iZ` factors through
`R` (`SubgroupFunctor.IsRepresentedBy.liftOfLE`) as a central `f : Z ⟶ R`. By
`isCentralFppfCover_restrictedProduct`, the product
`Z × (D_der ∩ R) → R` is a central fppf cover. By
`isCentralFppfCover_toDerivedPart`, the map from the preimage of `R` in `D_sc`
to `D_der ∩ R` is a central fppf cover. Commutation can be checked after an fpqc
cover (`AlgebraicFundamentalGroup.commute_of_fpqc`). So it is enough that the
image of `k` commutes with the image of `Z`, which is central, and with points
of `D_der ∩ R` coming from the preimage of `R` in `D_sc`. Such a point comes
from a point `c` of `R_sc` (by `CL.preimageR`), whose image in `R` is `c ≫ πR`
(by `comp_eq` and the monomorphism `R → D`). Since `k` is central in `R_sc`,
`k` commutes with `c`, and so do their images under `πR`.

## Provenance

Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009), §4.4, p. 144,
introduces `L_sc ⊇ R_sc` as the preimages of `L ⊇ R` in the simply connected
cover. The facts proved here are standard properties of Levi subgroups and
central isogenies of connected reductive groups: a Levi subgroup is the
centralizer of a cocharacter (and of its maximal central split torus), the
preimage of a Levi subgroup under a central isogeny is a Levi subgroup, and
`R` is generated by its intersection with the derived group and the central
torus of `D`. The source uses them without proof. The proofs here follow the
Library's formulation of subgroups as represented subgroup functors.
