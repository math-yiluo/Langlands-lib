# Smooth contragredients of finite-length representations of a dynamic Levi: proof

Module `Langlands.Representation.Aubert.General.DynamicLeviContragredientFiniteLengthProof`.

The theorem `Langlands.Aubert.General.dynamicLeviContragredientFiniteLength`
proves exactly `DynamicLeviContragredientFiniteLengthStatement.{u, uV}` (module
`Langlands.Representation.Aubert.General.PrerequisiteStatements`,
[statement](PrerequisiteStatements.md)). The universes stay independent: `u` is
the universe of the field and the group schemes, and `uV` is the universe of
the representation carriers.

```
theorem dynamicLeviContragredientFiniteLength :
    DynamicLeviContragredientFiniteLengthStatement.{u, uV}
```

## What is proved

Take a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`, a group scheme
`G : GroupScheme (Spec (CommRingCat.of F))` with `hG : IsConnectedReductive G`,
and a cocharacter `χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G`. Give
`G(F) = RationalPoint F G.X` the topology `rationalPointTopology F G.X`, as the
statement does with `letI`, and take any instance
`IsTopologicalGroup (RationalPoint F G.X)` for this topology, as the statement
does. The dynamic Levi `Z(χ)(F)` is the actual subgroup
`(Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))` of
`G(F)`, with the subspace topology and the topological-group structure that the
ambient instance induces on a subgroup. The conclusion is
`ContragredientPreservesFiniteLength.{u, uV} Z(χ)(F)` (module
`Langlands.Representation.Aubert.General.AlternatingOperator`): for every
smooth complex representation `A : SmoothRep.{0, u, uV} ℂ Z(χ)(F)` of finite
length (`A.HasFiniteLength`: finite composition length as a module over the
group algebra `ℂ[Z(χ)(F)]`), its smooth contragredient `A.contragredient` (the
published `Langlands.SmoothRep.contragredient`: the smooth vectors of the
algebraic dual with the dual action) has finite length.

The theorem covers the whole statement. The local field can have
characteristic zero or positive characteristic. The group `G` can be any
connected reductive group, including nonsplit, non-quasi-split and anisotropic
groups, and `χ` can be any cocharacter, including the trivial one. The theorem
has no hypotheses. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

Fix `F`, `G`, `hG` and `χ`. The proof installs the local instances of the
statement: `IsAffineHom G.X.hom` from `hG.isAffineHom`, `IsAffine G.X.left`
from `isAffine_of_isAffineHom`, and the topology `rationalPointTopology F G.X`.
It also installs `hG.smooth`, the smoothness of the structure morphism
`G.X.hom`; Mathlib's instances turn it into `LocallyOfFiniteType G.X.hom`.
It then introduces the topological-group instance and a finite-length
representation `A`, and combines three published results.

1. **Compact open subgroups are cofinal in `Z(χ)(F)`.** The published
   `Langlands.Aubert.General.dynamicCentralizer_compactOpenCofinal` (module
   `Langlands.Representation.Aubert.General.DynamicLeviTopology`,
   [page](DynamicLeviTopology.md)) holds for every nonarchimedean local field
   `F`, every group scheme `G` over `Spec F` with `IsAffine G.X.left` and
   `LocallyOfFiniteType G.X.hom`, and every cocharacter `χ`. For every
   topological-group instance on `rationalPointTopology F G.X`, it gives
   `CompactOpenCofinal Z(χ)(F)` for the subspace topology: every open subgroup
   of `Z(χ)(F)` contains a compact open subgroup. The two instances on `G`
   are the ones installed above.

2. **`A` is admissible.** The published
   `Langlands.Aubert.General.dynamicLeviFiniteLengthAdmissible` (module
   `Langlands.Representation.Aubert.General.DynamicLeviFiniteLengthAdmissibleProof`,
   [proof](DynamicLeviFiniteLengthAdmissibleProof.md)) proves
   `DynamicLeviFiniteLengthAdmissibleStatement.{u, uV}`. Applied to `F`, `G`,
   `hG`, `χ` and `A`, it says that `A` is admissible, because `A` has finite
   length. That statement installs the same affineness instances and the same
   topology on `G(F)`, and it needs no topological-group instance, so it
   applies to the same `A`.

3. **The smooth dual has finite length.** The published
   `Langlands.SmoothRep.contragredient_hasFiniteLength` (module
   `Langlands.Representation.Smooth.Contragredient.FiniteLengthProof`,
   [proof](../../Smooth/Contragredient/FiniteLengthProof.md)) takes a
   topological group with `CompactOpenCofinal`, an admissible smooth complex
   representation and a proof of its finite length, and proves that the smooth
   contragredient has finite length. Applied to `Z(χ)(F)`, step 1, step 2 and
   `A`, it gives `A.contragredient.HasFiniteLength`.

## Dependencies on representation-theoretic results

The dependencies below were checked at Library commit
`e85e36c7b9615ffc5c2bbf2c69bb6db093b34fd3` on 30 November 2026. The check was a
traversal of declarations, not of imports. It started from the theorem and
repeatedly expanded each reached constant defined in a module outside Lean,
Std, Mathlib and Mathlib's dependencies, with
`Lean.ConstantInfo.getUsedConstantsAsSet`, which covers its type and its value.
It placed each constant in its module with `Environment.getModuleIdxFor?`.

- The traversal reached 90,508 such constants, in 7,212 modules, all in
  `Langlands` and `Nyll` modules. Of these, 775 constants in 104 modules are
  in modules under `Langlands.Representation`.
- The traversal from `dynamicLeviFiniteLengthAdmissible` alone reached 90,425
  constants in 7,195 modules, none of them in a module under
  `Langlands.Representation.Classification`. The traversal from
  `dynamicCentralizer_compactOpenCofinal` alone reached none in such a module
  either.
- The traversal from `SmoothRep.contragredient_hasFiniteLength` alone reached
  138 constants in 23 modules, all under `Langlands.Representation`. Four of
  them are in a module under `Langlands.Representation.Classification`,
  namely `Langlands.Representation.Classification.SupercuspidalContragredientAux`:
  `Langlands.isIrreducible_of_smoothContragredient`,
  `Langlands.isIrreducible_smoothContragredient_iff_of_bidual`,
  `Langlands.eq_zero_of_smoothDual_annihilates` and
  `Langlands.isIrreducible_iff_of_equiv`. They are reached through
  `Langlands.SmoothRep.isIrreducible_contragredient_iff` (module
  `Langlands.Representation.Category.Contragredient`). They are the only
  constants of the whole traversal in a module under
  `Langlands.Representation.Classification`.
- These four lemmas are statements about an arbitrary topological group `G`
  and its smooth complex representations, not about `GL_n` or a
  classification. The first two say that if smooth functionals separate the
  vectors of every smooth representation, then irreducibility of the smooth
  dual implies irreducibility of the representation, and, when the canonical
  map to the smooth bidual is bijective, the converse. The third says that a
  vector annihilated by all smooth functionals is zero when the map to the
  smooth bidual is injective, and the fourth that an equivalence of
  representations preserves irreducibility. No reached constant is a
  classification theorem or an irreducible-admissibility theorem for `GL_n`.

Importing a module does not make its declarations dependencies. The import
closures of the imported proofs contain other classification modules, but the
traversal reaches only the four declarations above.

## Provenance

The source is D. Renard, *Représentations des groupes réductifs p-adiques*,
French version dated 9 July 2026 (source id
`renard-2026-representations-groupes-reductifs-padiques`). The theorem there
behind step 2 is VI.6.3 (a theorem of Howe, printed pp. 178–179, PDF
pp. 184–185): a smooth representation of the rational points of a connected
reductive group has finite length if and only if it is finitely generated and
admissible; the direction "finite length ⇒ admissible" is proved by induction
on the length from VI.2.2. The Levi subgroup `Z_G(χ)` is itself a connected
reductive group, so the theorem applies to it. The smooth dual is defined in
III.1.6 (printed p. 61, PDF p. 67). Its exactness is Lemma I.4.1 (printed
p. 23, PDF p. 29), and the fact that the smooth dual of an admissible simple
module is admissible and simple is Corollary I.5.1 (printed p. 26, PDF p. 32),
restated for representations in III.1.7 (printed p. 62, PDF p. 68). Together
they give, by induction on the length, that the smooth dual of an admissible
representation of finite length has finite length; the book does not state
this consequence separately.

The finite-length induction is the one implemented by
`SmoothRep.contragredient_hasFiniteLength`, whose page describes it. This
module adds no argument of its own: it composes the three published Library
theorems named above, after installing the instances that their statements
require.
