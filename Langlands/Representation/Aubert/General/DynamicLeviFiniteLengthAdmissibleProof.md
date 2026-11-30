# Finite length implies admissible for every dynamic Levi: proof

Module `Langlands.Representation.Aubert.General.DynamicLeviFiniteLengthAdmissibleProof`.

The theorem `Langlands.Aubert.General.dynamicLeviFiniteLengthAdmissible`
proves exactly `DynamicLeviFiniteLengthAdmissibleStatement.{u, uV}` (module
`Langlands.Representation.Aubert.General.PrerequisiteStatements`,
[statement](PrerequisiteStatements.md)). The universes stay independent: `u` is
the universe of the field and the group schemes, and `uV` is the universe of
the representation carriers.

```
theorem dynamicLeviFiniteLengthAdmissible :
    DynamicLeviFiniteLengthAdmissibleStatement.{u, uV}
```

## What is proved

Take a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`, a group scheme
`G : GroupScheme (Spec (CommRingCat.of F))` with `hG : IsConnectedReductive G`,
and a cocharacter `χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G`. Give
`G(F) = RationalPoint F G.X` the topology `rationalPointTopology F G.X`, as the
statement does with `letI`. The dynamic Levi `Z(χ)(F)` is the actual subgroup
`(Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))` of
`G(F)`, with the subspace topology. Let `A : SmoothRep.{0, u, uV} ℂ Z(χ)(F)` be
a smooth complex representation of finite length (`A.HasFiniteLength`: finite
composition length as a module over the group algebra `ℂ[Z(χ)(F)]`). Then `A`
is admissible (`A.IsAdmissible`): `A` is smooth, and for every open subgroup
`K` of `Z(χ)(F)` the space of `K`-fixed vectors is finite-dimensional over `ℂ`.

The theorem covers the whole statement. The local field can have
characteristic zero or positive characteristic. The group `G` can be any
connected reductive group, including nonsplit, non-quasi-split and anisotropic
groups, and `χ` can be any cocharacter, including the trivial one. The theorem
has no hypotheses. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

The module proves two generic lemmas and then the theorem.

1. **Finite length under a surjective change of group.**
   `isFiniteLength_asModule_comp_of_surjective` takes a field `k`, monoids `G`
   and `H`, a representation `ρ` of `G` on a `k`-vector space `V`, and a
   surjective homomorphism `f : H →* G`. If the module `ρ.asModule` over the
   monoid algebra `k[G]` has finite length, so does the module of `ρ.comp f`
   over `k[H]`. A subspace of `V` is `ρ`-invariant exactly when it is
   `ρ.comp f`-invariant, because `f` is surjective. This gives an order
   isomorphism between the two lattices of subrepresentations. Mathlib's
   `Subrepresentation.subrepresentationSubmoduleOrderIso` identifies each of
   them with the lattice of submodules of the corresponding module. The two
   module lengths are Krull dimensions of these submodule lattices
   (`Module.coe_length`), so they are equal
   (`Order.krullDim_eq_of_orderIso`). Finite length is a finite module length
   (`Module.length_ne_top_iff`). The proof uses only Mathlib.

2. **Transport along an isomorphism of topological groups.**
   `finiteLength_isAdmissible_of_continuousMulEquiv` takes topological groups
   `G` and `H` and `e : H ≃ₜ* G`. Suppose every finite-length object of
   `SmoothRep.{0, uH, uV} ℂ H` is admissible. Then every finite-length object
   `A` of `SmoothRep.{0, uG, uV} ℂ G` is admissible. The proof forms
   `B = SmoothRep.of (A.representation.comp e.toMonoidHom) _`, which is smooth
   by `Langlands.isSmooth_comp` (module
   `Langlands.Representation.Smooth.Transfer.PullbackProof`) because `e` is
   continuous. `B` has finite length by step 1, because `e` is surjective. So
   `B` is admissible by hypothesis. The published
   `Langlands.isAdmissible_comp_continuousMulEquiv_iff` (module
   `Langlands.Representation.CuspidalSupport.GroupTransport`) says that
   `A.representation.comp e.toMonoidHom` is admissible exactly when
   `A.representation` is. So `A` is admissible.

3. **The theorem.** Fix `F`, `G`, `hG` and `χ`. The proof sets up the local
   instances of the statement: `IsAffineHom G.X.hom` from `hG.isAffineHom`,
   `IsAffine G.X.left` from `isAffine_of_isAffineHom`, and the topology
   `rationalPointTopology F G.X`. Let `M = Dynamic.Affine.centralizerScheme χ`
   and `j = Dynamic.Affine.centralizerHom χ : M ⟶ G` (module
   `Langlands.GroupScheme.Dynamic.AffineRepresentability`). The published
   `Dynamic.Affine.isRepresentedBy_centralizerHom χ` says that `j`
   represents `Dynamic.centralizer χ` on every test scheme, and
   `Dynamic.Affine.isClosedSubgroup_centralizerHom χ` says that `j` is a closed
   subgroup.
   - **`M` is connected reductive.** The published
     `Langlands.GroupScheme.dynamicCentralizerReductive` (module
     `Langlands.GroupScheme.Dynamic.CentralizerReductiveProof`,
     [proof](../../../GroupScheme/Dynamic/CentralizerReductiveProof.md))
     proves `DynamicCentralizerReductiveStatement.{u}`: every closed
     representative of the dynamic centralizer of a cocharacter of a connected
     reductive group over a field is connected reductive. Applied to `F`, `G`,
     `hG`, `χ`, `M`, `j` and the two facts above, it gives
     `hM : IsConnectedReductive M`. The proof then sets up the same instances
     for `M`: `IsAffineHom M.X.hom` from `hM.isAffineHom`, `IsAffine M.X.left`,
     and the topology `rationalPointTopology F M.X`.
   - **`M(F)` is `Z(χ)(F)` as a topological group.** The published
     `Langlands.AlgebraicGeometry.PointTopology.rationalPointSubgroupHomeomorph`
     (module `Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup`),
     applied to `Dynamic.centralizer χ`, `j` and the two facts above, is an
     isomorphism of topological groups from `RationalPoint F M.X`, with
     `rationalPointTopology F M.X`, onto the subgroup
     `(Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))`
     of `RationalPoint F G.X`, with the subspace topology of
     `rationalPointTopology F G.X`. Its underlying map sends a point `p` to
     `p ≫ j.hom.hom` (`rationalPointSubgroupHomeomorph_apply_coe`). These are
     exactly the group and the topology in the statement.
   - **Conclusion.** The published
     `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible` (module
     `Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof`,
     [proof](RationalFiniteLengthAdmissibleProof.md)) proves
     `RationalPointsFiniteLengthAdmissibleStatement.{u, uV}`. At `F`, `M` and
     `hM` it says that every finite-length object of
     `SmoothRep.{0, u, uV} ℂ M(F)` is admissible, for the topology
     `rationalPointTopology F M.X`. Step 2, applied to the isomorphism above,
     turns this into the inner clause of the target for `Z(χ)(F)`.

The instances that the proof installs for `G` and `M` are the ones that the
statement and `RationalPointsFiniteLengthAdmissibleStatement` install. The
affineness instances are propositions, so the topologies agree definitionally.

## Dependencies on representation-theoretic results

The dependencies below were checked at Library commit
`20200b7e8cbaed9d5318c8f709fc813e536a81d4` on 30 November 2026. The check was a
traversal of declarations, not of imports. It started from the theorem and
repeatedly expanded each reached constant defined in a module outside Lean,
Std, Mathlib and Mathlib's dependencies, with
`Lean.ConstantInfo.getUsedConstantsAsSet`, which covers its type and its value.
It placed each constant in its module with `Environment.getModuleIdxFor?`.

- The traversal reached 90,425 such constants, in 7,195 modules: 90,424 in
  `Langlands` modules and one in a `Nyll` module. Of these, 693 constants in
  87 modules are in modules under `Langlands.Representation`.
- No reached constant is defined in a module under
  `Langlands.Representation.Classification`. In particular, the finite-length
  transfer of step 1 is proved in this module and does not use
  `Langlands.SmoothRep.pullbackFunctor_preservesFiniteLength`, whose proof
  uses a lemma of the module
  `Langlands.Representation.Classification.FiniteLengthProof`.
- The reached `Langlands.Representation` modules lie in the subdirectories
  `Aubert.General`, `Category`, `Compact`, `CompactCoefficient`,
  `CuspidalSupport`, `Exponents`, `Induction`, `Jacquet`, `Plancherel`,
  `Schur` and `Smooth`. Besides this module, they include the inputs of
  `rationalPointsFiniteLengthAdmissible` described on its
  [proof page](RationalFiniteLengthAdmissibleProof.md) (among them
  `Smooth.Admissibility.FiniteLengthReduction`,
  `Smooth.Admissibility.Extension`, `Smooth.Admissibility.JacquetCartan` and
  `CuspidalSupport.UniformAdmissibilityProof`), and the two transport modules
  of step 2, `Smooth.Transfer.PullbackProof` and
  `CuspidalSupport.GroupTransport`.

Importing a module does not make its declarations dependencies. The import
closure of `RationalFiniteLengthAdmissibleProof`, which this module imports,
contains classification modules, but the traversal reaches none of their
declarations.

## Provenance

The source is D. Renard, *Représentations des groupes réductifs p-adiques*,
French version dated 9 July 2026 (source id
`renard-2026-representations-groupes-reductifs-padiques`), VI.6.3, printed
pp. 178–179 (PDF pp. 184–185). The theorem there states, for the rational
points of a connected reductive group, that a smooth representation has finite
length if and only if it is finitely generated and admissible. The Levi
subgroup `Z_G(χ)` is itself a connected reductive group, so the theorem applies
to it. This file proves only that finite length implies admissible for
`Z_G(χ)(F)`, with the topology induced from `G(F)`. It proves neither that
finite length implies finitely generated nor the converse.

The proof does not repeat Renard's argument (induction on the length from
VI.2.2, printed p. 140) for the Levi. It identifies `Z_G(χ)(F)`, as a
topological group, with the rational points of a connected reductive group
scheme and applies the group-level theorem
`rationalPointsFiniteLengthAdmissible`, which follows that argument. The
generic lemmas of steps 1 and 2 are internal: they are standard facts about
representations under an isomorphism of topological groups. Apart from them,
this file composes the published Library theorems named above.
