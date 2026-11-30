# Renard VI.4.4, end of the proof of the Corollary: proof

Module `Langlands.Representation.CuspidalSupport.RationalInertiaBlockNoetherianModulesProof`.
Namespace `Langlands.CuspidalSupport`. Universe parameters `uF, uV`.

`rationalInertiaBlockNoetherianModules :
RationalInertiaBlockNoetherianModulesStatement.{uF, uV}` proves exactly the
statement of module
`Langlands.Representation.CuspidalSupport.RationalInertiaBlockNoetherianModulesStatement`
([Markdown](RationalInertiaBlockNoetherianModulesStatement.md)), at arbitrary
universes `uF` and `uV`, with the statement's binders and premises unchanged.
The module contains this one theorem and no other declaration.

Source: David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.4.4,
the last sentence of the proof of the Corollary, printed p.159 / PDF p.165
("La catégorie `M(G)[π]` est donc équivalente à la catégorie des modules à
droite sur une algèbre noethérienne"), with VI.4.1, printed pp.149–151.

## What is proved

For a nonarchimedean local field `F`, a connected reductive `G` over `F`, a
maximal split torus `i` and a generic cocharacter `ν`, with the statement's
standard-cocharacter, relative-root-system and unipotent-closedness premises
and its local compactness, nonarchimedean-group and Hausdorff instances on
`G(F)`, and for every irreducible smooth complex representation `π` of `G(F)`
that is cuspidal in the sense of `Aubert.General.IsCuspidal`, there are a ring
`R` with carrier in `Type (max uF uV)`, a `ℂ`-algebra structure on it, proofs
that `R` and `Rᵐᵒᵖ` are noetherian rings (that is, `R` is left and right
noetherian), and an equivalence of categories

`RationalInertiaBlock G (rationalInertiaBaseLift G π) ≌ ModuleCat.{max uF uV} Rᵐᵒᵖ`.

The witness `R` is the endomorphism ring, in the block, of the compact
induction `Π` from the common norm kernel of an irreducible subrepresentation
of the restriction of `π`, as in Renard. No hypothesis is added. The axioms
used are `propext`, `Classical.choice` and `Quot.sound`.

## Proof

After introducing the data of the statement, the proof has five steps.

1. **An irreducible summand `ρ`.** The theorem
   `rationalNormKernelConstituent_of_finiteRestriction` (module
   `RestrictionConstituentExistence`), applied to the proof
   `rationalNormKernelFiniteRestriction` of VI.3.2(ii) (module
   `RationalNormKernelFiniteRestrictionProof`), gives an irreducible
   subrepresentation `W` of the restriction of `π` to the common norm kernel
   `H = Plancherel.rationalCommonNormKernel G`. Let
   `ρ = SmoothRep.subrepresentation (SmoothRep.restrictSubgroup H π) W` and
   let `j : ρ ⟶ SmoothRep.restrictSubgroup H π` be the inclusion
   `SmoothRep.subtype`, injective by `SmoothRep.subtype_injective`.
2. **VI.4.1 Theorem.** `rationalSummandHomEquivalence` (module
   `RationalSummandHomEquivalenceProof`,
   [Markdown](RationalSummandHomEquivalenceProof.md)) applied to `π`, `ρ` and
   `j` gives a proof `hmem` that `Π = ind_H^{G(F)} ρ` (the object
   `(Induction.compactInductionFunctor H).obj (SmoothRep.toRep.obj ρ)`) lies
   in the block `rationalInertiaBlockProperty G (rationalInertiaBaseLift G π)`,
   and that for the object `P = ⟨Π, hmem⟩` of the block the functor
   `preadditiveCoyonedaObj P` is an equivalence from the block to
   `ModuleCat (End P)ᵐᵒᵖ`.
3. **VI.4.4 Corollary.** `rationalSummandEndNoetherian` (module
   `RationalSummandEndNoetherianProof`,
   [Markdown](RationalSummandEndNoetherianProof.md)) applied to the same data
   gives that `End Π`, the endomorphism ring in the smooth category, and its
   opposite ring are noetherian.
4. **Endomorphisms in the block.** Morphisms of Mathlib's full subcategory
   `ObjectProperty.FullSubcategory` are wrapped in a structure, so `End P` and
   `End Π` are different types. The ring isomorphism `e : End P ≃+* End Π` is
   Mathlib's multiplicative isomorphism `FullyFaithful.mulEquivEnd` for the
   fully faithful inclusion of the block, with additivity holding by `rfl`.
   Mathlib's `isNoetherianRing_of_ringEquiv`, applied to `e.symm` and to
   `e.op.symm : (End Π)ᵐᵒᵖ ≃+* (End P)ᵐᵒᵖ`, makes `End P` and `(End P)ᵐᵒᵖ`
   noetherian.
5. **The witness.** `R = End P`, a type in `Type (max uF uV)`, with its ring
   structure from the preadditive structure of the block. Its `ℂ`-algebra
   structure is Mathlib's instance `Algebra R (End X)` for an `R`-linear
   category: the smooth category `SmoothRep` is a full subcategory of `Rep ℂ`,
   and the block a full subcategory of it, each `ℂ`-linear by
   `CategoryTheory.Linear.fullSubcategory`. The equivalence is
   `(preadditiveCoyonedaObj P).asEquivalence`.

## Correspondence with Renard

Renard's `A` is `End_G(Π)` and the equivalence is the functor
`F_Π = Hom_G(Π, •)` of VI.4.1, the right `A`-module structure on `Hom_G(Π, Y)`
being precomposition; `preadditiveCoyonedaObj P` is this functor with values in
modules over `(End P)ᵐᵒᵖ`. Renard's noetherianity is that of the Corollary,
proved in the Library through the center of `End Π` and its finiteness over
that center (see the Markdown of `RationalSummandEndNoetherianProof`). The
proof uses the endomorphism ring in the block, which the ring isomorphism of
step 4 identifies with Renard's `End_G(Π)`.

## Imports

| Module | Used for |
| --- | --- |
| `Langlands.Representation.CuspidalSupport.RationalInertiaBlockNoetherianModulesStatement` | the statement proved |
| `Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceProof` | `rationalSummandHomEquivalence` (VI.4.1 Theorem) |
| `Langlands.Representation.CuspidalSupport.RationalSummandEndNoetherianProof` | `rationalSummandEndNoetherian` (VI.4.4 Corollary) |
| `Langlands.Representation.CuspidalSupport.RestrictionConstituentExistence` | `rationalNormKernelConstituent_of_finiteRestriction` |
| `Langlands.Representation.CuspidalSupport.RationalNormKernelFiniteRestrictionProof` | `rationalNormKernelFiniteRestriction` (VI.3.2(ii)) |
