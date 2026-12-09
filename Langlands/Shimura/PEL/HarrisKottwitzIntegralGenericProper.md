# Proper generic fibres of the integral Harris moduli schemes in the division case

This module proves `IntegralGenericProperStatement D C P h compatibility` (stated in
`HarrisKottwitzIntegralModelAssembly`) from two inputs: existence and finiteness of the
integral representing schemes at every prime (`IntegralRepresentabilityExistenceStatement`),
and the division-case extension of rational classes over discrete valuation rings
(`DivisionCMDiscreteValuativeExistenceStatement`, stated in
`HarrisTaylorCMDivisionPremiseStatements`). Both are hypotheses here; this module does not
prove them.

The argument is the valuative criterion of properness, tested on discrete valuation rings
(compare EGA II 7.3.8; [Stacks, Lemma 32.15.4, Tag 05JY](https://stacks.math.columbia.edu/tag/05JY)), applied to the generic fibre `R_K` of a representing scheme `R`. Kottwitz
([J. Amer. Math. Soc. 5 (1992), §5](https://doi.org/10.1090/S0894-0347-1992-1124982-1))
proves properness in the division case by the valuative criterion together with semistable
reduction; here the extension of rational classes over discrete valuation rings is a
hypothesis. Points of `R_K` with values in a
Noetherian `K`-algebra `B`, lying over a given structure map `Spec B ⟶ Spec K`, are classes of
the rational product presheaf at `Spec B` with that structure map (a locally Noetherian test
base), through the comparison
`genericFibreComparison` between the generic fibre of the integral moduli functor and the
rational product presheaf at the hyperspecial level `Kp`. Classes of the rational product
presheaf at a tame level `U` are classes of the disconnected rational class tower at the
product level `Kp × U`, read over the CM conjugate base (`cmConjugationBaseFunctor`).

## Declarations

- `PrimeLocalHyperspecialLevel.smallProductLevel Kp hU : SmallCMLevel D`: for a sufficiently
  small tame level `U`, the product level `Kp × U` (`Kp.productLevelFunctor.obj U`) as a
  small CM level. Smallness is `cmPrimeToProperty_of_primeToSufficientlySmall` applied to
  the level `Kp.dividingLevel` at the places above `p`.
- `rationalProductPresheaf_map_specTestMap_surjective_of`: let `φ : B' → B` be a map of
  Noetherian rings and `β : Spec B' ⟶ Spec K`, and write `c = cmConjugationBaseMap E K`. If
  restriction of classes of the disconnected rational class tower along the test morphism
  `specTestMap φ (β ≫ c)` is surjective at the product level `Kp × U`, then restriction of
  classes of the rational product presheaf along `specTestMap φ β` is surjective at `U`. The
  proof identifies the conjugate of the test morphism over `β` with the test morphism over
  `β ≫ c` up to isomorphisms of test objects, whose restriction maps are bijective.
- `IntegralRepresentation.exists_lift_genericFibre`: under the same surjectivity hypothesis,
  for a representing scheme `R` at `U`, every point `α : Spec B ⟶ R_K` lying over
  `Spec φ ≫ β` extends to a point `γ : Spec B' ⟶ R_K` lying over `β` with
  `Spec φ ≫ γ = α`. Here `R_K` is `Limits.pullback R.structureMap (primeLocalGenericMap K p)`.
  The point `α` gives a class over `B`; by representability and `genericFibreComparison` the
  restriction map of `Hom(-, R)` along the test morphism is surjective, and a preimage of
  that class gives `γ`.
- `IntegralRepresentation.isProper_genericFibre`: let `R` represent the integral moduli
  functor at a sufficiently small tame level `U`, with structure morphism separated, locally
  of finite type and quasi-compact. If `CMLevelDiscreteValuativeExistenceStatement` holds at
  the small level `Kp.smallProductLevel hU`, then
  `pullback.snd R.structureMap (primeLocalGenericMap K p)` is proper. Separatedness, finite
  type and quasi-compactness pass to the base change. Universal closedness follows from
  `Langlands.AlgebraicGeometry.universallyClosed_of_forall_isDiscreteValuationRing_hasLift`
  (`K` is Noetherian): for a valuative square with a discrete valuation ring `V` and
  fraction field `L`, the hypothesis at `V`, `L` and the structure morphism composed with
  `c` gives the surjectivity needed by `exists_lift_genericFibre`, whose lift is the
  diagonal of the square.
- `integralGenericProper_of_discreteValuativeExistence`: `IntegralGenericProperStatement`
  from `IntegralRepresentabilityExistenceStatement` at every prime and datum and
  `DivisionCMDiscreteValuativeExistenceStatement`. The existence statement gives that the
  structure morphism of every representing scheme at a sufficiently small level is
  separated, locally of finite type and quasi-compact; the division-case statement gives the
  hypothesis of `isProper_genericFibre` at `Kp.smallProductLevel hU`.

The lifting and properness results (`rationalProductPresheaf_map_specTestMap_surjective_of`,
`exists_lift_genericFibre`, `isProper_genericFibre` and
`integralGenericProper_of_discreteValuativeExistence`) use the instance `[IsCMField K]`, which
follows from the hypotheses on `E` and `K` by `IsCMField.ofCMExtension E K`. The constructor
`smallProductLevel` uses only the CM-extension hypotheses and does not take this instance.
Every declaration depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.
