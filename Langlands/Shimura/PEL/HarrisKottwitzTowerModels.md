# Common models at a place of finitely many Harris levels and étale tower maps

The module works with the same hypotheses as
`Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel`: the unitary datum `D`, the
signature charts `C`, the named prerequisite statements `preservation` through
`htor`, the representability statement `q` with its chosen level
representations, finiteness of `A` over `ℚ`, a number field `K` with a
finite-dimensional algebraic representation `ρ` of the base-changed rational
involution, and the dual-scheme statements `existence` and `geometry`. The level
schemes are the objects `(representedCMOverTower … chosen).obj U` over the
reflex field `F`, whose underlying scheme is that of the chosen representation
at `U`. For a small level `U` with the rigidity hypothesis
`CMGeometricCoarseRigidity … U.obj` and a rational prime `ℓ`, the coefficient
diagram is `cmHarrisCoefficientSystem … q U ρ ℓ … existence geometry hRigid`,
as in that module.

## The coefficient model on a given coproduct of component models

`exists_cmHarrisCoefficientModel_on_componentCoproduct` takes a small level `U`
with rigidity, a place `v` of `F` above a rational prime `p`, a rational prime
`ℓ ≠ p`, finiteness of the set of connected components of the level scheme, and
for every component `c`:

- a scheme `𝒳 c` with a smooth proper morphism `f c` to the spectrum of the
  trait ring `CMIntegralTraitRing v` (the localization of the integers of `F`
  at `v`);
- a morphism `j c` from the component to `𝒳 c` such that the square with the
  restricted structure morphism of the component and
  `cmIntegralTraitGenericMap v` is a pullback;
- an abelian scheme `B c` over `𝒳 c` whose base change along `j c` is
  isomorphic to the abelian scheme of the representative at `c`.

It concludes that there is a `CMHarrisCoefficientModel` of the full torsion
coefficient diagram at `U` together with an isomorphism over the trait from its
model to the coproduct `∐ 𝒳` with structure morphism `Sigma.desc f`, under which
the generic inclusion of the coefficient model becomes `coproductModelMap`, the
morphism from the level scheme to `∐ 𝒳` that is `j c` followed by the coproduct
inclusion on each component.

The proof follows `cmHarrisCoefficientModel_of_componentModels` with the
component models fixed in advance: the coproduct is smooth and proper and has
the level scheme as generic fibre (`isPullback_coproductModelMap`). For each
exponent `r`, `exists_cmHarrisCoefficientTorsor_component_extension` extends the
coefficient torsor on every component, and the associated sheaf of the coproduct
torsor is a finite locally constant extension of the `r`-th stage, annihilated by
the `r`-th power of the coefficient prime. These powers lie outside the prime of
the trait because `ℓ ≠ p`. `finiteLocallyConstantDiagramExtension` lifts the
transition maps. The model of the resulting coefficient model is
`Over.mk (Sigma.desc f)` itself, so the isomorphism is the identity.

## Models of several levels with their étale maps

`CMHarrisTowerModels lev hRigid src tgt k v` bundles, for a family of small levels
`lev i` (`i : I`) with rigidity hypotheses `hRigid i`, morphisms of levels
`k a : lev (src a) ⟶ lev (tgt a)` (`a : α`) and a place `v` of `F` above a
rational prime `p`:

- schemes `model i` over the trait at `v`, with smooth and proper structure
  morphisms;
- morphisms `genericInclusion i` from the level schemes such that the squares
  with `cmIntegralTraitGenericMap v` are pullbacks (`genericPullback`);
- morphisms `arrow a : model (src a) ⟶ model (tgt a)` over the trait that are
  étale and finite and satisfy
  `genericInclusion (src a) ≫ arrow a = (tower map of k a) ≫ genericInclusion (tgt a)`
  (`genericInclusion_arrow`);
- the property `coefficientModel`: for every `i` and every rational prime
  `ℓ ≠ p` there is a coefficient model of the full torsion diagram at `lev i`
  with coefficient prime `ℓ`, and an isomorphism over the trait from its model
  to `model i` under which its generic inclusion becomes `genericInclusion i`.

The models and arrows do not depend on `ℓ`.

`exists_cmHarrisTowerModels` takes, besides the module hypotheses:

- a finite index type `I`, small levels `lev i` for `i : I`, and the rigidity
  hypothesis at every `lev i`;
- a finite index type `α`, maps `src tgt : α → I` and morphisms of levels
  `k a : lev (src a) ⟶ lev (tgt a)` whose maps of level schemes
  `((representedCMOverTower … chosen).map (k a)).left` are étale.

The normal projections `representedCMNormalProjection`, which are the images of
`smallCMInclusion`, and the residual automorphisms, which are images of
`smallCMNormalInverseArrow` (`representedCMNormalQuotientAction_mk`), are such
maps when they are étale.

The conclusion is a finite set `S₀` of rational primes such that for every
`p ∉ S₀` and every place `v` of `F` above `p` there is a
`CMHarrisTowerModels lev hRigid src tgt k v`.

The proof applies `exists_componentPlaceModels_with_etaleMaps` to the level
schemes, whose components are finite in number
(`cmLevelRepresentation_finite_connectedComponents`) and smooth and proper over
`F` (`cmLevelRepresentation_component_smooth_proper`), with the representative
abelian schemes on the components and the étale tower maps. Its finite set of
places of `F` is replaced by the finite set of rational primes below them
(`Global.exists_finset_not_liesOver`). At a place `v` above a prime outside this
set, `model i` is the coproduct of the component models and `genericInclusion i`
is `coproductModelMap`. `arrow a` is the morphism that sends the model of a component
`c` by the component arrow to the model of the component `componentMap c` and
then into the coproduct. It lies over the trait because each component arrow
does. It is étale because étaleness is local on the source. It is proper because
its composite with the separated structure morphism of `model (tgt a)` is the proper
structure morphism of `model (src a)`. An étale morphism is locally quasi-finite,
and proper together with locally quasi-finite gives finite. The generic-fibre
square is checked on each component, where it is the component square from
`exists_componentPlaceModels_with_etaleMaps` together with
`componentHom_ι`. The coefficient models come from
`exists_cmHarrisCoefficientModel_on_componentCoproduct` applied to the
component models at each level.
