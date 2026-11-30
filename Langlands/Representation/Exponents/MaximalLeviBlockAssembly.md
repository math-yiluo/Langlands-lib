# Essential surjectivity in the encoding of `MaximalLeviBlockStatements`

Module
`Langlands.Representation.Exponents.MaximalLeviBlockAssembly`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

This module holds two supporting conditional lemmas for Renard, *Représentations des groupes
réductifs p-adiques* (2026), VII.1.3, Corollary (iii), printed p.226 / PDF p.232. The
lemmas restate results of the modules `MaximalLeviBlockSplitting`, `MaximalLeviBlockEssSurj`,
`MaximalLeviBlockInduction` and `MaximalLeviBlockStatementsFromInputsProof` in the setting
and encoding of the target `MaximalLeviBlockStatements`, and combine them. They contain no new
mathematics. Both are proved, and the only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## `leviTwistBlock_projection_of_isSupercuspidal`

Hypothesis: `hJoint : BruhatTits.SpecialCompact.JointSpecialCompactBasisExistenceStatement`.

Setting: a nonarchimedean local field `k`, group schemes `P` and `M` over `Spec k`, and a
rational Levi `l : M ⟶ P` (`hl : IsRationalLeviSubgroup l`). The points of `M` carry
`leviPointTopology l hl`, as in the target, with arbitrary `LocallyCompactSpace` and
`NonarchimedeanGroup` instances. `ρ` is an irreducible smooth representation of `M(F)` all of
whose proper Jacquet modules vanish. This is the target's supercuspidality hypothesis `hcusp`.

Conclusion: every smooth `Z` of `M(F)` has a surjection `π : Z ⟶ X` such that

1. every irreducible subquotient of `X` is an unramified twist of `ρ`, in the target's
   linear-equivalence form `IsTwist`;
2. `π` is surjective;
3. no irreducible subquotient of `SmoothRep.kernel π` is an unramified twist of `ρ`.

So `X` lies in the target's `InBlockM`.

Proof. Apply `exists_unramifiedTwistBlock_projection_of_compactRestriction`
(`MaximalLeviBlockSplitting`). Its inputs are supplied as follows:

- `M` is connected reductive: `hl.isConnectedReductive`;
- the `T2Space` instance on `M(F)`: `rationalPoint_t2Space k M`;
- the restriction of `ρ` to `Plancherel.rationalCommonNormKernel M` has compact smooth-dual
  coefficients: the published `compactRestriction_of_isSupercuspidal`
  (`RepresentedCompactRestrictionSupercuspidal`, Renard VI.2.1). Its premises are the proved
  `parabolicDynamic`, `standardCocharacter` and `relativeRootSystem`, the hypothesis
  `hJoint`, and `hcusp`.

The Library proves `JointSpecialCompactBasisExistenceStatement` as
`jointSpecialCompactBasisExistence`; this lemma keeps it as a hypothesis.

## `maximalLeviBlock_essSurj`

Hypotheses:

- `hThm : MaximalLeviSupercuspidalReducibilityStatement.{u, max u v}` (the VII.1.3 Theorem);
- `h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v}` (Renard VI.5.2);
- `hassoc : LeviSupercuspidalInductionAssociationStatement.{u, max u v}` (Renard VI.5.4);
- `hJoint : JointSpecialCompactBasisExistenceStatement.{u}`.

Setting: exactly the binders, premises, topologies, instances and `let`-bound predicates
`IsTwist`, `InBlockM` and `InBlockG` of `MaximalLeviBlockStatements`. The non-self-associate
premise is `hw`.

Inner hypothesis `hε` (the counit input). Let `X` be in `InBlockM`. Let
`ε : r_P (i_P X) ⟶ X` be an intertwiner that sends the Jacquet class `mk f` of each
`f ∈ i_P X` to the evaluation `f(1)`. Then `ε` is surjective. Also, every intertwiner from
`SmoothRep.kernel ε` to an object of `InBlockM` is zero. This is the Frobenius counit
`leviCounit` (module `MaximalLeviBlockCounit`), and the two conclusions are proved as
`leviCounit_blockInput` (module `MaximalLeviBlockFullness`).

Conclusion: every `Y` in `InBlockG` is isomorphic to `i_P X` for some `X` in `InBlockM`. This
is the essential-surjectivity conjunct of the target's part (iii).

Proof. Apply the abstract `leviInduction_essSurj_of_blockInputs` (`MaximalLeviBlockEssSurj`)
with `Twist := IsTwist` and the target's `InBlockM` and `InBlockG`. Its inputs are:

- `InBlockG` is closed under subquotients: by `smoothSubquotientTransitivity`;
- detection (ii): the second conjunct of `maximalLeviBlock_irreducible_detection hThm`
  (`MaximalLeviBlockStatementsFromInputsProof`);
- induction sends `InBlockM` into `InBlockG`: `leviInduction_subquotient_isSubquotient_twist
  h52 hassoc` (`MaximalLeviBlockInduction`);
- the splitting: `leviTwistBlock_projection_of_isSupercuspidal hJoint`, at universe
  `max u v`;
- the counit input: `hε`.

Lean detail: if the B1 goal is closed by `exact hB1 Z`, elaboration times out while it unfolds
the `let`-bound `InBlockM` and `IsTwist`. So the proof destructures the witness and closes the
two block conditions separately.

## Relation to the source

Renard proves (iii) through the adjunction of `r_D` and `i_P^G`, Lemma VI.7.2 (iii) and
VI.5.3 (printed pp.226–227 / PDF pp.232–233). The route here is described in `MaximalLeviBlockEssSurj.md`.
Let `Y` be in the block and let `X` be the block part of `r_P Y`. The Frobenius adjunct
`Y → i_P X` of the projection is injective and surjective, by detection (ii), the counit input
and the fact that induction sends `InBlockM` into `InBlockG`.
