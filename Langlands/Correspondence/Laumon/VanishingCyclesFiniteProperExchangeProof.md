# Proper exchange of vanishing cycles with finite coefficients

Module `Langlands.Correspondence.Laumon.VanishingCyclesFiniteProperExchangeProof`. It proves
`Langlands.Henniart.Laumon.VanishingCyclesFiniteProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`):

    theorem vanishingCyclesFiniteProperExchange :
        VanishingCyclesFiniteProperExchangeStatement.{u}

The statement says: for a finite discrete commutative topological ring `T`, the condensed ring
`Λ = Profinite.continuousMapRingObj T`, two strict charts with trait models
`M₁ = traitNearbyModel ι₁ f₁` and `M₂ = traitNearbyModel ι₂ f₂`, a proper morphism `a` of the
strict charts, a morphism `a'` of their special fibres, a morphism of models
`φ : M₁.Hom M₂ a a'` with `φ.total = a`, cartesian squares `hi` of special fibres and `hε` of
generic fibres, and a complex `K` on the first strict chart whose image under the finite
coefficient comparison `finiteCoefficientDerivedEquivalence` is bounded below of étale origin,
there is a morphism of triangles `θ` from the vanishing-cycles triangle of `Ra_* K` to `Ra'_*` of
the vanishing-cycles triangle of `K` whose first component is the base change map of `hi` (the
mate of `(pullbackSquareComparison Λ hi.toCommSq).hom` along `La^* ⊣ Ra_*` and `La'^* ⊣ Ra'_*`),
whose second component is the pushforward exchange of nearby cycles of `φ`, and whose three
components are isomorphisms.

The classical result closest to it is the proper exchange of nearby cycles, SGA 7 XIII (2.1.7.1),
p. 101: the morphism `RΨ Rf_* ⟶ Rf_* RΨ`, an isomorphism for proper `f` by the proper base
change theorem, in the setting of SGA 7 XIII 2.1.1, p. 98 (a henselian trait, bounded below
complexes, coefficients in a torsion ring prime to the residue characteristic). The
vanishing-cycles triangle of that setting is SGA 7 XIII (2.1.2.4), p. 100,
`sp^* i^* K ⟶ (RΨ(K))_η ⟶ RΦ(K) ⟶ (sp^* i^* K)[1]`, on the étale topos of `X_s ×_s η`. Here
`sp : X_s ×_s η ⟶ X_s` is the projection of étale topoi of SGA 7 XIII (1.2.4.1), p. 91. The term
`(RΨ(K))_η` is the generic component of `RΨ(K)`, which lives on `X_s ×_s S`, in the notation of
SGA 7 XIII (2.1.2.2), p. 99; the diagram on p. 100 prints it as `RΨ_η(K_s)`. The triangle
`chartVanishingTriangle`, `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]`, is the geometric version on the
strict special fibre, with no Galois action. The statement proved here differs from (2.1.7.1)
in two ways. It concerns morphisms between the chosen vanishing-cycles triangles, not the
functor `RΨ` alone. It allows every finite discrete
commutative ring `T`, with no condition relating `T` to the residue characteristic. It is
derived in this module from two theorems of the weil-conjectures package whose only hypotheses
on `T` are those of the statement: finite-coefficient proper base change, and the
finite-coefficient invertibility of the pushforward exchange of nearby cycles. The specialization
square is completed to a morphism of distinguished triangles, and the third component is
invertible by the two-out-of-three property of such morphisms.

The module imports `Langlands.Correspondence.Laumon.VanishingCycles`,
`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle`,
`Langlands.Correspondence.Laumon.TraitNearbyModelAffine` and
`Langlands.Tactic.ExactModProofsReducible`. The two results it uses from the weil-conjectures
package are `AlgebraicGeometry.ProEtale.CondensedRing.isIso_baseChangeMap_app_of_isProper_finiteCoefficient`
(proper base change with finite coefficients) and
`AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_finiteCoefficient`
(the pushforward exchange of nearby cycles of a proper morphism of models is invertible with
finite coefficients).

## Results

- `isIso_mateEquiv_traitNearbyModel_finiteCoefficient`: for `a` proper and `hi` cartesian, the
  component at `K` of the mate of `(pullbackSquareComparison Λ hi.toCommSq).hom` along
  `derivedUpperStarLowerStarAdjunction Λ a` and `derivedUpperStarLowerStarAdjunction Λ a'` is an
  isomorphism, for `K` as in the statement. This is proper base change for the square of special
  fibres, written as a mate.
- `isIso_pushforwardExchange_app_traitNearbyModel_finiteCoefficient`: for `a` proper, `φ.total = a`
  and `hi`, `hε` cartesian, the component at `K` of `φ.pushforwardExchange Λ` is an isomorphism.
- `vanishingCyclesFiniteProperExchange`: the statement.

## Proofs

**Base change map in mate form.** The weil-conjectures package defines the base change map
`baseChangeMap Λ sq` of a commutative square as `Adjunction.exchangeRight` of the two adjunctions
`La^* ⊣ Ra_*`, `La'^* ⊣ Ra'_*` and `pullbackSquareComparison Λ sq`, and
`Adjunction.exchangeRight_eq_mateEquiv` identifies it with the mate of
`(pullbackSquareComparison Λ sq).hom`. The proof first proves this equation `e` for the square
`hi.toCommSq` as it is written in the statement, rewrites the goal with `← e`, and applies
`isIso_baseChangeMap_app_of_isProper_finiteCoefficient T hi K hK`.

The rewriting is done on the goal, at the elaborated form of the statement, rather than by
instantiating a general lemma: in the mate as stated, the square `hi` is a square of the trait
models, whose upper-right object is `(traitNearbyModel ι₁ f₁).total`, while the adjunctions are
those of `a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂`. The two objects are equal by unfolding
`traitNearbyModel`, `NearbyCyclesModel.galoisLayer` and `strictChartModel`, but a general mate
lemma instantiated at them makes the kernel unfold these definitions inside the derived functors
and comparison isomorphisms, which exceeds the heartbeat limit. For the same reason the proof
supplies the instance `IsProper a` with the source of `a` written as
`(traitNearbyModel ι₁ f₁).total`, the form in which the weil-conjectures lemma reads the square.

**Pushforward exchange.** From `φ.total = a` the proof transfers properness of `a` to `φ.total`
and the square `hi` to one with `φ.total` in place of `a`, and applies
`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_finiteCoefficient T φ hi' hε K hK`.
That lemma also asks the generic inclusion `M₁.j` to be quasi-compact and quasi-separated; Lean
finds both from the instance `isAffineHom_traitNearbyModel_j` (module
`Langlands.Correspondence.Laumon.TraitNearbyModelAffine`), since an affine morphism is
quasi-compact and quasi-separated.

**The theorem.** `exists_vanishingCyclesProperExchange` (module
`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle`) at `Λ`, `φ`, `φ.total = a`,
`hi.toCommSq` and `K` gives a morphism of triangles `θ` with `θ.hom₁` the mate above and
`θ.hom₂` the pushforward exchange. These two equations agree with the first two clauses of the
statement except at proofs: the statement and the triangle module are elaborated in different
contexts, and the proofs of instance arguments in them have propositions that write the category
of abelian groups once as `Ab` and once as `AddCommGrpCat`. The tactic
`exact_mod_proofs_reducible` (module `Langlands.Tactic.ExactModProofsReducible`) passes from one
form to the other; a direct `exact` exceeds the heartbeat limit. With the equations in the form of
the statement, `θ.hom₁` and `θ.hom₂` are isomorphisms by the two lemmas above, and `θ.hom₃` is an
isomorphism by `isIso_hom₃_of_vanishingCyclesProperExchange`, the two-out-of-three property for
morphisms of distinguished triangles.
