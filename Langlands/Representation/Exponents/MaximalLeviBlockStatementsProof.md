# Renard VII.1.3, Corollary: the block of a non-self-associate supercuspidal

Module `Langlands.Representation.Exponents.MaximalLeviBlockStatementsProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

`maximalLeviBlockStatements : MaximalLeviBlockStatements.{u, v}` proves the statement of
the module `MaximalLeviBlockStatements`: for a maximal proper rational parabolic `P = MN` of a
connected reductive group `G` over a nonarchimedean local field `F`, and an irreducible
supercuspidal smooth representation `ρ` of `M(F)` that no element of `G(F)` normalizing `M`
outside `M(F)` conjugates to an unramified twist of itself,

* (i) the induction `i_P^G σ` of every unramified twist `σ` of `ρ` is irreducible;
* (ii) every nonzero object of the block `InBlockG` of `G(F)` has a normalized Jacquet module
  with an irreducible subquotient that is an unramified twist of `ρ`;
* (iii) `i_P^G` sends the block `InBlockM` of `M(F)` into `InBlockG`, is full and faithful on
  `InBlockM`, and every object of `InBlockG` is isomorphic to the induction of an object of
  `InBlockM`.

The module also contains `maximalLeviBlockStatements_of_inputs`, which derives the same
statement from two hypotheses,
`h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v}` (Renard VI.5.2) and
`hassoc : LeviSupercuspidalInductionAssociationStatement.{u, max u v}` (Renard VI.5.4).
The only axioms used by `maximalLeviBlockStatements` are `propext`, `Classical.choice` and
`Quot.sound`.

## Proof of `maximalLeviBlockStatements`

Apply `maximalLeviBlockStatements_of_inputs` to the theorems
`leviInductionNoSupercuspidalSubquotient` (module
`LeviInductionNoSupercuspidalSubquotientProof`) and `leviSupercuspidalInductionAssociation`
(module `LeviSupercuspidalInductionAssociationProof`), both instantiated at universes
`.{u, max u v}`. The carrier universe is `max u v` because the representations of the
statement have carriers in `Type (max u v)`.

## Proof of `maximalLeviBlockStatements_of_inputs`

Two results are obtained first, without the hypotheses `h52` and `hassoc`:

* `hJoint`: the joint special-compact basis `jointSpecialCompactBasisExistence` (module
  `Langlands.BruhatTits.SpecialCompact.JointBasisProof`);
* `hThm : MaximalLeviSupercuspidalReducibilityStatement.{u, max u v}`, the reducibility
  criterion of the VII.1.3 Theorem, from `maximalLeviReducibilityFromJointBasis hJoint`
  (module `MaximalLeviReducibilityFromJointBasisProof`).

After introducing the binders of the statement, with its topologies and instances and the
`let`-bound predicates `IsTwist`, `InBlockM` and `InBlockG`, the six conjuncts are proved as
follows.

1. **(i) and (ii).** Both come from `maximalLeviBlock_irreducible_detection hThm` (module
   `MaximalLeviBlockStatementsFromInputsProof`), which argues as follows.
   * *(i).* Let `σ` be an unramified twist of `ρ`. It is irreducible and supercuspidal, like
     `ρ`. If `i_P^G σ` were reducible, the criterion `hThm` would give an element of `G(F)`
     normalizing `M`, outside `M(F)`, that conjugates `σ` to an unramified twist of `σ`.
     Composing the twists, the same element conjugates `ρ` to an unramified twist of `ρ`,
     against the non-self-associate hypothesis `hw`. So `i_P^G σ` is irreducible.
   * *(ii).* Let `Y` be a nonzero object of `InBlockG`. It has an irreducible subquotient `τ`
     (`SmoothRep.RenardIrreducibleExistence.exists_irreducible_subquotient`). By the
     definition of `InBlockG`, `τ` is a subquotient of `i_P^G σ` for an unramified twist `σ`
     of `ρ`, and `i_P^G σ` is irreducible by (i), so `τ ≅ i_P^G σ`. Under Frobenius
     reciprocity (`leviFrobeniusReciprocity`), the identity of `i_P^G σ` corresponds to a
     map `r_P i_P^G σ ⟶ σ`, the counit. It is nonzero because the correspondence is
     injective and `i_P^G σ`, being irreducible, is nonzero. Hence it is surjective, because
     `σ` is irreducible. So `σ`
     is a quotient of `r_P i_P^G σ ≅ r_P τ`. The Jacquet functor is exact
     (`leviParabolicFunctorsExact`), so `r_P τ` is a subquotient of `r_P Y`. By transitivity
     of subquotients, `σ` is an irreducible subquotient of `r_P Y` that is an unramified
     twist of `ρ`.
2. **(iii), into the block.** `leviInduction_subquotient_isSubquotient_twist h52 hassoc`
   (module `MaximalLeviBlockInduction`): every irreducible subquotient of `i_P^G X`, for `X` in
   `InBlockM`, is a subquotient of the induction of an unramified twist of `ρ`.
3. **Objects of `InBlockM` are supercuspidal.** `inTwistBlock_properJacquet_subsingleton h52`
   (module `MaximalLeviBlockCuspidality`) shows that every proper normalized Jacquet module
   of every object of `InBlockM` is zero. This is the fact `hsc` used by the next two steps.
4. **(iii), fullness.** `leviInduction_full_of_inTwistBlock` (module
   `MaximalLeviBlockFullness`), from `hsc` and the non-self-associate hypothesis `hw`. The
   block `InTwistBlock Ξ ρ` of that module, with `Ξ` the unramified characters of `M(F)`,
   unfolds to `InBlockM`, so the result has the required type.
5. **(iii), essential surjectivity.** `leviCounit_blockInput` (module
   `MaximalLeviBlockFullness`) gives the counit facts: for `X` in `InBlockM`, every
   `ε : r_P i_P X ⟶ X` given by evaluation at `1` is surjective, and every map from its kernel
   to an object of `InBlockM` is zero. `maximalLeviBlock_essSurj hThm h52 hassoc hJoint`
   (module `MaximalLeviBlockAssembly`) takes these facts as its last hypothesis and gives, for
   every `Y` in `InBlockG`, an `X` in `InBlockM` with `i_P^G X ≅ Y`. It uses `hJoint` a second
   time, for the compact restriction of `ρ` to the common norm kernel (Renard VI.2.1). From
   it, every smooth representation `Z` of `M(F)` gets a surjection `π : Z ⟶ X` onto an
   object of `InBlockM` whose kernel is twist-free: no irreducible subquotient of `kernel π`
   is an unramified twist of `ρ` (modules `MaximalLeviBlockSplitting` and
   `MaximalLeviBlockAssembly`). The argument (module
   `MaximalLeviBlockEssSurj`) takes this projection `π : r_P Y ⟶ X` for `Z = r_P Y` and its
   Frobenius adjunct `η : Y ⟶ i_P^G X`, and shows that `η` is bijective.
   * *Injectivity.* The kernel `K` of `η` is in `InBlockG`, which is closed under
     subquotients. If `K` were nonzero, detection (ii) would give an irreducible subquotient
     `σ` of `r_P K` that is an unramified twist of `ρ`. The map `r_P K ⟶ r_P Y` is injective
     by exactness, and its composite with `π` is zero because `η` vanishes on `K`. So `σ`
     would be a subquotient of the twist-free `kernel π`.
   * *Surjectivity.* The cokernel `C` of `η` is a quotient of `i_P^G X`, so it is in
     `InBlockG` by step 2 and closure under subquotients. If `C` were nonzero, detection
     (ii) would give an irreducible subquotient `σ` of `r_P C` that is an unramified twist of
     `ρ`. Since `π = ε ∘ r_P(η)` and `π` is surjective, `r_P C` is a quotient of `kernel ε`.
     By the counit facts, the projection `π_C` of `r_P C` onto its part in `InBlockM` is then
     zero, so `σ` would be a subquotient of the twist-free `kernel π_C`.
6. **(iii), faithfulness.** `leviInductionFunctor_faithful` makes `i_P^G` faithful, and the
   inclusion `InBlockM.ι` of the full subcategory is faithful, so the composite is faithful by
   instance resolution.

## Relation to the source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VII.1.3, Corollary and its proof, printed pp. 226–227 (PDF pp. 232–233).
Literature ID `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

**Part (i).** As in Renard, it is deduced directly from the VII.1.3 Theorem ("Le premier
point découle immédiatement du théorème").

**Part (ii).** Renard states that `r_D`, the Jacquet functor `r_P^G` followed by the
projection onto `M(M)_D`, is faithful on the block. By Lemma A.VIII.1 it suffices that
`r_D(π) ≠ 0` for every nonzero `π` of the block. The exactness of `r_D` reduces this to an
irreducible `π`. By (i), such a `π` is `i_P^G(ρ)` with `ρ ∈ D`, or `i_{P'}^G(ρ')` with
`ρ' ∈ w·D`, and Proposition VI.5.3, which describes the Jacquet modules of the induction of
a supercuspidal representation through the geometric lemma, shows `r_D(π) ≠ 0`.

The statement proved here is the nonvanishing itself, in the form "the Jacquet module has an
irreducible subquotient that is an unramified twist of `ρ`"; the functor `r_D` and
Lemma A.VIII.1 do not occur. The Lean proof makes the same reduction to an irreducible
subquotient by exactness and the same use of (i). In place of VI.5.3 it uses Frobenius
reciprocity: the counit `r_P i_P^G σ ⟶ σ` is nonzero, so `σ` is a quotient of `r_P i_P^G σ`.
The second case `i_{P'}^G(ρ')` does not occur, because `InBlockG` is defined by occurrence in
the inductions `i_P^G σ` from the one parabolic `P`.

**Part (iii).** Renard uses the adjunction between `r_D` and `i_P^G`. The unit
`α_π : π → i_P^G r_D(π)` is injective by Lemma VI.7.2 (iii). The counit
`β_τ : r_D i_P^G τ → τ` is an isomorphism by VI.5.3, which Renard cites there as the
geometric lemma. The composite `β ∘ r_D(α)` is the identity, so `r_D(α_π)` is an
isomorphism, and `α_π` is an isomorphism because `r_D` is exact and faithful. The Lean proof
has the same structure in a different arrangement, and it does not construct the functor
`r_D`.

* The role of `r_D(π)` is played by the target `X` of the projection `π : r_P Y ⟶ X` with
  twist-free kernel (module `MaximalLeviBlockSplitting`), and the role of `α` by the
  Frobenius adjunct `η : Y ⟶ i_P^G X` of that projection.
* The injectivity of `η` does not use Lemma VI.7.2 (iii). It is proved from detection (ii)
  and the twist-free kernel of the projection, as in step 5: a nonzero kernel of `η` would
  put an unramified twist of `ρ` among the subquotients of `kernel π`.
* The surjectivity of `η` replaces the argument with `β ∘ r_D(α)`. It uses detection (ii) on
  the cokernel, the identity `π = ε ∘ r_P(η)`, and the counit facts, which are the form of
  "`β` is an isomorphism" used here: `ε` is surjective, and its kernel has no nonzero map to
  the block (module `MaximalLeviBlockEssSurj`).
* The counit facts and fullness are proved from the filtration of `r_P i_P` given by the
  geometric lemma (VI.5.1): for `X`, `X'` in the block, every map `r_P i_P X → X'` factors
  through the evaluation counit, because the pieces of the filtration at the non-identity
  double cosets admit no nonzero map to the block (module `MaximalLeviBlockFullness`).
* The into-block property, which Renard takes for granted, is derived from VI.5.2, VI.5.3
  and VI.5.4 (module `MaximalLeviBlockInduction`). It holds for representations of infinite
  length.
