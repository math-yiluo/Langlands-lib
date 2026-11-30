# Renard VII.1.3, Corollary (ii)–(iii) for the functor `r_D`

Module `Langlands.Representation.Exponents.MaximalLeviBlockProjectionProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

`maximalLeviBlockProjectionEquivalence : MaximalLeviBlockProjectionEquivalenceStatement.{u, v}`
proves the statement of the module `MaximalLeviBlockProjectionStatement`. The setting is that of
`MaximalLeviBlockStatements`: a connected reductive group `G` over a nonarchimedean local field
`F`, a maximal proper rational parabolic `P = MN`, and an irreducible supercuspidal smooth
representation `ρ` of `M(F)` whose inertial class `D` is not fixed by the nontrivial element of
`W(M, *)`. All carriers lie in `Type (max u v)`. The blocks are `InBlockM` (`M(M)_D`) and
`InBlockG` (`M(G)_Ω`). The theorem proves:

* (a) the inclusion `InBlockM.ι` has a left adjoint, that is, the projection of the smooth
  representations of `M(F)` onto `M(M)_D` exists;
* (b) for every left adjoint `L` of `InBlockM.ι`, with adjunction `adjL`, put
  `r_D := InBlockG.ι ⋙ r_P^G ⋙ L` and let `adj` be the composite of the first adjointness
  `leviFirstAdjointnessAdjunction` (`r_P^G ⊣ i_P^G`) with `adjL`. Then `r_D` is faithful, the
  unit `adj.unit.app Y.obj : Y → i_P^G r_D(Y)` is an isomorphism for every object `Y` of
  `InBlockG`, and some equivalence `E : InBlockG ≌ InBlockM` has `E.functor = r_D` and an
  inverse with `E.inverse ⋙ InBlockG.ι ≅ InBlockM.ι ⋙ i_P^G`.

It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Proof

The theorem is one application of the reduction
`maximalLeviBlockProjectionEquivalence_of_decomposition_of_blocks` (module
`MaximalLeviBlockProjectionReduction`). The reduction proves the target from two hypotheses,
`RationalCuspidalInertiaDecompositionStatement.{u, max u v}` and
`MaximalLeviBlockStatements.{u, v}`. They are supplied by two theorems:

* `CuspidalSupport.rationalCuspidalInertiaDecomposition.{u, max u v}` (module
  `Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionProof`),
  Renard VI.3.3.1. An irreducible representation whose normalized Jacquet modules along the
  proper standard parabolics vanish splits the whole smooth category into its inertia block
  and the complement. This is used at the carrier universe `max u v`, which is the universe of
  the representations of the target.
* `maximalLeviBlockStatements.{u, v}` (module
  `Langlands.Representation.Exponents.MaximalLeviBlockStatementsProof`), Renard VII.1.3,
  Corollary (i)–(iii), in the encoding by `InBlockM` and `InBlockG` that the target also
  uses.

Both theorems are imported, so neither statement is a hypothesis of
`maximalLeviBlockProjectionEquivalence`.

The reduction argues as follows.

1. **Clause (a).** The reduction applies VI.3.3.1 to the Levi `M`, which is connected
   reductive by `hl.isConnectedReductive`, with its topology `leviPointTopology l hl` and the
   published local compactness and nonarchimedean instances of the Levi points. It chooses a
   maximal split torus of `M` extending the trivial torus
   (`exists_maximalSplitTorus_extension`) and a generic cocharacter
   (`IsSplitTorus.exists_genericCocharacter`). The structural inputs of VI.3.3.1 come from
   `standardCocharacter`, `relativeRootSystem`, `isClosed_unipotent_of_isNonarchimedeanLocalField`
   and `rationalPoint_t2Space`. The hypothesis on `ρ` says its normalized Jacquet modules along
   every proper rational parabolic of `M` vanish. The theorem
   `isCuspidal_of_all_represented_parabolics_of_standardCocharacter` turns this into the
   standard cuspidality that VI.3.3.1 requires. The resulting category decomposition gives a
   left adjoint of the inclusion of the block `rationalInertiaBlockProperty M ρ`
   (`Renard.IsCategoryDecomposition.isRightAdjoint_ι`). This block equals `InBlockM`:
   `isRationalInertiaRelated_iff_linearEquiv` shows that the categorical unramified-twist
   relation of VI.3.3.1 is the linear-equivalence formula `IsTwist` of the target.
2. **Clause (b).** Part (iii) of `MaximalLeviBlockStatements` says three things about the
   composite `InBlockM.ι ⋙ i_P^G`: its values lie in `InBlockG`, it is full and faithful, and
   every object of `InBlockG` is isomorphic to one of its values. The reduction applies
   `Renard.fullSubcategory_adjunction_equivalence` (module
   `Langlands.CategoryTheory.FullSubcategoryAdjunctionEquivalence`) to the adjunction
   `adj : r_P^G ⋙ L ⊣ InBlockM.ι ⋙ i_P^G`. That lemma lifts the right adjoint to a functor
   `I : InBlockM ⥤ InBlockG`, which is an equivalence, and restricts `adj` along the fully
   faithful `InBlockG.ι` to an adjunction `r_D ⊣ I`
   (`Adjunction.restrictFullyFaithful`). The left adjoint `r_D` of an equivalence is an
   equivalence (`Adjunction.isEquivalence_left_of_isEquivalence_right`), so it is faithful.
   The unit of `r_D ⊣ I` is an isomorphism. The image of its component at `Y` under
   `InBlockG.ι` is `adj.unit.app Y.obj`, which is therefore an isomorphism. Finally
   `E := r_D.asEquivalence` has `E.functor = r_D` by definition. Uniqueness of right
   adjoints gives `E.inverse ≅ I`, and `I ⋙ InBlockG.ι ≅ InBlockM.ι ⋙ i_P^G`.

## Relation to the source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VII.1.3, Corollary (ii)–(iii) and its proof, printed pp. 226–227 (PDF
pp. 232–233), and the decomposition (VI.3.3.1), printed p. 145 (PDF p. 151). Literature ID
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

Renard takes the projection onto `M(M)_D` from the decomposition VI.3.3.1. The proof here
does the same for clause (a), with the projection characterized as a left adjoint of the
inclusion.

For (ii) and (iii), Renard proves that `r_D` is faithful by nonvanishing on irreducibles
(Lemma A.VIII.1 and Proposition VI.5.3). He then shows that the adjunction morphism
`α_π : π → i_P^G r_D(π)` is injective (Lemma VI.7.2 (iii)) and that the counit is an
isomorphism (geometric lemma, VI.5.3). The proof here uses neither argument directly. It takes
the full faithfulness and essential surjectivity of `i_P^G` on the block from
`maximalLeviBlockStatements` and then argues purely categorically: a left adjoint of an
equivalence is an equivalence with invertible unit. Faithfulness of `r_D` and the isomorphism
`α_π` follow. The source arguments enter only through the proof of `maximalLeviBlockStatements`,
whose Markdown compares them with Renard's proof.
