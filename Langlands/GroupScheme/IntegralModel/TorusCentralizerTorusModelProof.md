# Reductive models of centralizers of split tori, containing the torus model (proof)

Module `Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModelProof` proves

- `Langlands.GroupScheme.IntegralModel.torusCentralizerTorusModel :
  TorusCentralizerTorusModelStatement.{u}`

with no added hypothesis. The statement is defined in
`Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModel`, whose Markdown explains it and
gives its sources. In words: over a nonarchimedean local field `F` with valuation ring `𝒪`, let
`𝒟` be a reductive model of `D`, `t : T ⟶ D` a maximal torus with a reductive model `𝒯` and a
model morphism `φ : 𝒯 ⟶ 𝒟` extending `t`, and `r : R ⟶ D` the centralizer of a split torus
`a : A ⟶ R`, with `tR : T ⟶ R` and `tR ≫ r = t`. Then `R` has a reductive model `ℛ` with a
model morphism `ℛ ⟶ 𝒟` extending `r`, `ℛ(𝒪) = 𝒟(𝒪) ∩ R(F)`, and a model morphism `𝒯 ⟶ ℛ`
extending `tR`. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Results used

- `exists_factor_maximalTorus_of_isRepresentedBy_torusCentralizer` (module
  `Langlands.GroupScheme.IntegralModel.TorusCentralizerModelReduction`): `a ≫ r` factors through
  the maximal torus `t`.
- `Langlands.GroupScheme.IntegralModel.torusModelCocharacter` (module
  `Langlands.GroupScheme.IntegralModel.TorusCocharacterProof`), the proof of
  `TorusModelCocharacterStatement`: a cocharacter of the generic fibre of a torus model over
  `𝒪` extends to a cocharacter of the model.
- The integral dynamic centralizer model `DynamicCentralizer.model` with its closed inclusion
  `DynamicCentralizer.inclusion` (module `Langlands.GroupScheme.IntegralModel.DynamicCentralizer`),
  and the reductivity results `dynamicCentralizerReductive` and
  `isReductive_of_reductive_localField`.

## Auxiliary lemma

`Dynamic.range_le_centralizer_comp`: for a homomorphism `i : C ⟶ G` from a commutative group
scheme and a cocharacter `b : 𝔾ₘ ⟶ C`, the range of `i` lies in the dynamic centralizer of
`b ≫ i`. On points: `b(s)` and `x` commute in `C`, so `i(b(s))` and `i(x)` commute in `G`, and
the orbit map `s ↦ i(b(s)) i(x) i(b(s))⁻¹` is constant, equal to `i(x)`. The proof is that of
`Dynamic.range_comp_le_centralizer_comp` (module
`Langlands.GroupScheme.Dynamic.OppositeCellContraction`) with an arbitrary point of `C` in
place of a point of a second cocharacter.

## Proof

`torusCentralizerTorusModel_of_torusModelCocharacter` derives the statement from
`TorusModelCocharacterStatement`, and `torusCentralizerTorusModel` applies it to
`torusModelCocharacter`. The first part of the argument repeats the construction of
`torusCentralizerModel_of_torusModelCocharacter` (module
`Langlands.GroupScheme.IntegralModel.TorusCentralizerModelReduction`):

1. The generic and special fibres of `𝒟` are connected reductive. The split torus `A` has a
   cocharacter `ν` with `Z_D(ν ≫ a ≫ r) = Z_D(a ≫ r)`
   (`IsSplitTorus.exists_cocharacter_centralizer_eq`), and `a ≫ r = f ≫ t` for some
   `f : A ⟶ T`.
2. `𝒯` is commutative (`isCommMonObj_group`) and is a relative torus
   (`relativeTorus_of_commutative_reductive`). By `TorusModelCocharacterStatement` the
   cocharacter `ν ≫ f` of `T` extends to a cocharacter `χ` of `𝒯`. Put `χD = χ ≫ φ`. Its
   generic fibre is `ν ≫ a ≫ r`, so `r` represents the dynamic centralizer of the generic
   fibre of `χD` and is a closed subgroup.
3. `ℛ = DynamicCentralizer.model 𝒟 χD r` is the integral dynamic centralizer of `χD`, with
   generic fibre identified with `R`, and `DynamicCentralizer.inclusion` is a closed model
   morphism `ℛ ⟶ 𝒟` extending `r`. Both fibres of `ℛ` are connected reductive
   (`dynamicCentralizerReductive`), so `ℛ` is reductive. The equality
   `𝒟(𝒪) ∩ R(F) = ℛ(𝒪)` follows from the closed model morphism
   (`Hom.mem_integralPoints_of_map_mem` and `Hom.map_mem_integralPoints`).

The new part is the model morphism `𝒯 ⟶ ℛ`:

4. By the auxiliary lemma applied to `C = 𝒯` and `i = φ`, the range of `φ` lies in the dynamic
   centralizer of `χD = χ ≫ φ`. That centralizer is represented by the inclusion of the
   integral dynamic centralizer (`Dynamic.Affine.isRepresentedBy_centralizerHom`), so `φ`
   factors as `ψ ≫ inclusion` for a homomorphism `ψ : 𝒯 ⟶ ℛ`
   (`SubgroupFunctor.IsRepresentedBy.exists_comp_eq`).
5. To show that `ψ` extends `tR`, it suffices to check the generic equality after composing
   with `r`, because `r` represents a subgroup functor (`IsRepresentedBy.hom_ext`). After
   composing with `r`, the identification of the generic fibre of `ℛ` turns into the generic
   fibre of the inclusion (`DynamicCentralizer.genericIso_hom_comp`). Then the generic fibre of
   `ψ ≫ inclusion = φ` gives `t = tR ≫ r` (`φ.generic_comm` and `tR ≫ r = t`).
