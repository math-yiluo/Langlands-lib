# Models of the preimages of Levi subgroups in the simply connected cover (reduction proof)

Module `Langlands.GroupScheme.IntegralModel.CoverLeviModelReduction` proves

- `Langlands.GroupScheme.coverLeviModelReduction : CoverLeviModelReductionStatement.{u}`,

that is, `CoverLeviModelStatement` follows from `SimplyConnectedCoverModelStatement` and
`TorusCentralizerTorusModelStatement`. The statement is defined in
`Langlands.GroupScheme.IntegralModel.CoverLeviModelReductionStatement`, whose Markdown explains
the three propositions involved. The axioms used are `propext`, `Classical.choice` and
`Quot.sound`. The module also proves two auxiliary results, described below.

## Notation

`D` is a connected reductive group over a nonarchimedean local field `F` with a reductive model
`𝒟` over `𝒪 = 𝒪[F]`, `t : T ⟶ D` a maximal torus with a reductive model `𝒯 ⟶ 𝒟`,
`d : D_der ⟶ D` the derived subgroup and `π : D_sc ⟶ D_der` its simply connected cover. The
Levi subgroups `L = Z_D(A)` and `R = Z_D(B)` contain `T`, with `T ⊆ R ⊆ L`, and
`ls : L_sc ⟶ D_sc`, `rs : R_sc ⟶ L_sc` represent the preimages of `L` and `R` in `D_sc`. For a
homomorphism `χ` from a torus, `Z(χ)` is the subgroup functor `torusCentralizer χ`.

## Auxiliary results

- `SubgroupFunctor.IsRepresentedBy.comap_of_comp_mono`: if a subgroup functor `P` of `G` is
  represented by `i ≫ j` with `j` a monomorphism, then `P.comap j` is represented by `i`. The
  proof compares ranges and cancels the monomorphism `j`.
- `exists_cocharacter_torusCentralizer_eq_comap`: over a field, for a simply connected cover
  `π` of the derived subgroup `d` of a connected reductive group `G` and a homomorphism
  `a : A ⟶ G` from a split torus, there is a cocharacter `Ψ : 𝔾ₘ ⟶ D_sc` with
  `Z(Ψ) = Z(a).comap (π ≫ d)`. The proof:
  1. `reductiveCentralDerivedProduct` (module
     `Langlands.GroupScheme.Reductive.CentralDerivedProductProof`) writes `G` as an epimorphic
     image of `Z × D₀` with `Z` central and `D₀` a derived subgroup. Transporting along the
     isomorphism `D₀ ≅ D_der`, whose two maps to `G` represent the same subgroup, the product
     map `Z × D_der ⟶ G` is an epimorphism. Then `CoverPreimage.isCentralFppfCover_centralProduct`
     makes it a central fppf cover.
  2. `centralizingCocharacter` (module `Langlands.GroupScheme.Rational.GenericTorusCocharacter`)
     gives a cocharacter of `A` whose composite `χ` with `a` has `Z(χ) = Z(a)`; the comparison
     with the dynamic centralizer is `torusCentralizer_gm_eq_dynamicCentralizer`.
  3. `CoverPreimage.exists_cover_cocharacter` (module
     `Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralizer`) gives `Ψ` with
     `Z(Ψ ≫ π ≫ d) = Z(χ)`.
  4. Since `π` is a central isogeny, `Z(Ψ) = Z(Ψ ≫ π).comap π`
     (`IsCentralIsogeny.torusCentralizer_comap`). Since `d` is a monomorphism,
     `Z(Ψ ≫ π) = Z(Ψ ≫ π ≫ d).comap d` (`torusCentralizer_comp_comap_of_mono`). Combining these
     gives `Z(Ψ) = Z(a).comap (π ≫ d)`.

## Proof of the reduction

`coverLeviModel_of_inputs` derives `CoverLeviModelStatement` from the two inputs, and
`coverLeviModelReduction` is this theorem.

1. *The model of the cover.* `SimplyConnectedCoverModelStatement` gives a reductive model `𝒮`
   of `D_sc` with `𝒮(𝒪)` the preimage of `𝒟(𝒪)` under `π ≫ d`, a maximal torus
   `t' : T' ⟶ D_sc` and `g : T' ⟶ T` with `t' ≫ π ≫ d = g ≫ t`, and a reductive model `𝒯'`
   of `T'` with a model morphism `𝒯' ⟶ 𝒮`.
2. *Cocharacters for `L_sc` and `R_sc`.* Since `l` represents `Z(a ≫ l)` and `r ≫ l`
   represents `Z(b ≫ r ≫ l)`, the auxiliary result applied to `a ≫ l` and to `b ≫ r ≫ l` gives
   cocharacters `Ψ_L`, `Ψ_R` of `D_sc`. Then `ls` represents `Z(Ψ_L)` and `rs ≫ ls` represents
   `Z(Ψ_R)`. In particular `ls` is a closed subgroup
   (`IsSplitTorus.isClosedSubgroup_torusCentralizer`).
3. *The torus of the cover lies in `R_sc`.* From `t' ≫ π ≫ d = (g ≫ tR) ≫ r ≫ l`, the range of
   `t'` lies in the preimage of `R`, so `t' = tRs ≫ rs ≫ ls` for some `tRs : T' ⟶ R_sc`
   (`IsRepresentedBy.exists_comp_eq`). As `ls` is a closed subgroup, `tRs ≫ rs` is a maximal
   torus of `L_sc` (`IsMaximalTorus.of_comp`).
4. *The cocharacters factor.* Each cocharacter lies in its own centralizer
   (`range_le_torusCentralizer`), so `Ψ_L = a_L ≫ ls` and `Ψ_R = b_R ≫ rs ≫ ls`. Thus `ls`
   represents `Z(a_L ≫ ls)`. By `torusCentralizer_comp_comap_of_mono` and
   `comap_of_comp_mono`, `rs` represents `Z(b_R ≫ rs)`, the centralizer of `b_R` in `L_sc`.
5. *The model of `L_sc`.* `TorusCentralizerTorusModelStatement` for `𝒮`, the maximal torus
   `t'` with model `𝒯'`, `r := ls`, `tR := tRs ≫ rs` and the split torus `𝔾ₘ` with `a_L` gives
   a reductive model `ℒ` of `L_sc` with `ℒ(𝒪) = 𝒮(𝒪).comap ls` and a model morphism
   `𝒯' ⟶ ℒ`.
6. *The model of `R_sc`.* `TorusCentralizerTorusModelStatement` for `ℒ`, the maximal torus
   `tRs ≫ rs` with the model morphism `𝒯' ⟶ ℒ` from step 5, `r := rs`, `tR := tRs` and `𝔾ₘ`
   with `b_R` gives a reductive model `ℛ` of `R_sc`. It has a model morphism `ℛ ⟶ ℒ` extending
   `rs`, and `ℛ(𝒪) = ℒ(𝒪).comap rs`.
7. *Integral points.* `ℒ(𝒪) = (𝒟(𝒪).comap (π ≫ d)).comap ls = 𝒟(𝒪).comap (ls ≫ π ≫ d)` by
   `Subgroup.comap_comap` and functoriality of `rationalPoints.map`. This and step 6 are the
   conclusions of `CoverLeviModelStatement`.

The model morphism `𝒯' ⟶ ℒ` provided by `TorusCentralizerTorusModelStatement` in step 5 is
what makes step 6 possible: it is the torus-model hypothesis needed to apply the statement a
second time, inside `ℒ`.
