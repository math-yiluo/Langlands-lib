# Normalized Jacquet restriction to dynamic Levi subgroups preserves finite length: proof

Module `Langlands.Representation.Aubert.General.DynamicJacquetFiniteLengthProof`.

The theorem `Langlands.Aubert.General.dynamicJacquetFiniteLength` proves exactly
`Langlands.Aubert.General.DynamicJacquetFiniteLengthStatement.{u, uV}` (module
`Langlands.Representation.Aubert.General.PrerequisiteStatements`,
[statement](PrerequisiteStatements.md)). It has no hypotheses.

```
theorem dynamicJacquetFiniteLength : DynamicJacquetFiniteLengthStatement.{u, uV}
```

## What is proved

Let `F : Type u` be a nonarchimedean local field (`Field F`, `ValuativeRel F`,
`TopologicalSpace F`, `IsNonarchimedeanLocalField F`) of any characteristic. Let
`G : GroupScheme (Spec (CommRingCat.of F))` be connected reductive
(`hG : IsConnectedReductive G`), and let `χ : 𝔾_m → G` be any cocharacter over
`F`. Give `G(F) = RationalPoint F G.X` the topology `rationalPointTopology F G.X`,
which the statement fixes. Assume, as the statement does, `LocallyCompactSpace`
and `NonarchimedeanGroup` for this topology and `hU : IsClosed U(χ)(F)`. Then the
normalized Jacquet functor
`jacquetFunctor.{u, uV} (dynamic_isSemidirectDecomposition χ (Over.mk (𝟙 _))) hU`
preserves finite length (`SmoothRep.PreservesFiniteLength`). This is the
Haar-normalized coinvariant functor `SmoothRep ℂ G(F) ⥤ SmoothRep ℂ Z(χ)(F)` of
`P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)`. It sends every smooth complex representation of
`G(F)` of finite length over `ℂ[G(F)]` to a smooth representation of the subgroup
`Z(χ)(F)` of finite length over `ℂ[Z(χ)(F)]`.

The group `G` can be nonsplit, non-quasi-split or anisotropic. The cocharacter is
arbitrary; `χ` trivial gives `P(χ) = Z(χ) = G` and `U(χ)` trivial. The field
universe `u` and the carrier universe `uV` are independent, and the Jacquet
modules are carried in `uV`. The axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

The proof introduces the binders of the statement and sets up the same local
instances as the statement (`IsAffineHom G.X.hom`, `IsAffine G.X.left`,
`rationalPointTopology F G.X`). It then applies the generic assembly
`preservesFiniteLength_jacquetFunctor_of_iwahoriContraction` (module
`Langlands.Representation.Aubert.General.JacquetFiniteLengthAssembly`,
[page](JacquetFiniteLengthAssembly.md)) to the decomposition
`dynamic_isSemidirectDecomposition χ (Over.mk (𝟙 _))`, the statement's `hU`, and
`Ubar = U(χ⁻¹)(F)`, the `F`-points of `Dynamic.unipotent (Dynamic.inverseCocharacter χ)`.
The assembly needs four inputs:

1. **Compact quotient.** `BruhatTits.dynamicParabolicQuotientCompact F G hG χ`
   (module `Langlands.BruhatTits.Parabolic.QuotientCompactProof`) proves that both
   coset spaces of `P(χ)(F)` in `G(F)` are compact for this topology. Its second
   component is the instance `CompactSpace (Induction.LeftQuotient P(χ)(F))`.
2. **Contraction basis.** `dynamic_hasIwahoriContractionBasis`, below.
3. **Finite length implies admissible on `G(F)`.**
   `rationalPointsFiniteLengthAdmissible.{u, uV} F G hG` (module
   `Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof`).
4. **Howe's criterion on `Z(χ)(F)`.** `dynamicLevi_hasFiniteLength_of_admissible_finite`,
   below.

Inside the assembly, the Jacquet module of a finite-length representation is
admissible (Corollaire of VI.6.1, via `isAdmissible_jacquetFunctor_obj_of_iwahoriContraction`)
and finitely generated (VI.1.3, via
`JacquetFiniteGeneration.finite_of_hasFiniteLength_of_compactQuotient`). Howe's
criterion on `Z(χ)(F)` then gives finite length.

### Howe's criterion on the dynamic Levi

`dynamicLevi_hasFiniteLength_of_admissible_finite F G hG χ` says the following.
Give `Z(χ)(F) ≤ G(F)` the subspace topology. Then every admissible
`B : SmoothRep.{0, u, uV} ℂ Z(χ)(F)` whose module is finitely generated over
`MonoidAlgebra ℂ Z(χ)(F)` has finite length. Proof:

- `Dynamic.Affine.centralizerHom χ : Dynamic.Affine.centralizerScheme χ ⟶ G`
  represents the dynamic centralizer and is a closed subgroup
  (`Dynamic.Affine.isRepresentedBy_centralizerHom`,
  `Dynamic.Affine.isClosedSubgroup_centralizerHom`, module
  `Langlands.GroupScheme.Dynamic.AffineRepresentability`).
- `GroupScheme.dynamicCentralizerReductive` (module
  `Langlands.GroupScheme.Dynamic.CentralizerReductiveProof`) proves that every
  closed representative of `Z(χ)` is connected reductive. So the group scheme
  `Dynamic.Affine.centralizerScheme χ` is connected reductive.
- `rationalPointSubgroupHomeomorph` (module
  `Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup`) gives an
  isomorphism of topological groups `e` from the `F`-points of that group scheme,
  with their own `rationalPointTopology`, onto `Z(χ)(F)` with the subspace
  topology.
- The pullback `SmoothRep.pullback e B` is finitely generated, by
  `NoetherianRepresentation.finite_comp_surjective_iff` (module
  `Langlands.Representation.Exponents.LeviInductionFiniteTypeReduction`). It is
  admissible by `isAdmissible_comp_continuousMulEquiv` (module
  `Langlands.Representation.CuspidalSupport.GroupTransport`).
- Howe's criterion `SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength.{u, uV}`
  (module `Langlands.Representation.Smooth.Admissibility.HoweProof`), applied to
  the connected reductive group `Dynamic.Affine.centralizerScheme χ`, gives the
  pullback finite length.
- `FiniteLengthAssembly.finiteLength_comp_surjective_iff` (module
  `Langlands.Representation.Classification.FiniteLengthProof`) carries finite
  length back to `B`. Pulling back along the surjection `e` does not change the
  lattice of group-algebra submodules.

### Contraction basis for the dynamic parabolic

`dynamic_hasIwahoriContractionBasis F G hG χ` proves
`Jacquet.HasIwahoriContractionBasis U(χ)(F) Z(χ)(F) U(χ⁻¹)(F)` on the topology
`rationalPointTopology F G.X`. It assumes the local-compactness and
nonarchimedean instances that the statement provides. Proof:

- `T2Space F` comes from `BruhatTits.localField_t2Space F`.
- `RationalPointFamily.dynamic_hasOppositeIwahoriContractionBasis` (module
  `Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityReduction`)
  gives an element `g` such that compact open subgroups with Iwahori
  factorization and contraction by `g` lie in every identity neighbourhood of
  `G(F)`. The point topology of that theorem is `rationalPointTopology F G.X`.
- `Jacquet.HasOppositeIwahoriContractionBasis.hasIwahoriContractionBasis` (same
  module) passes to the Levi. An open subgroup of `Z(χ)(F)` is the trace of an
  open set of `G(F)` containing `1`. A basis member inside that open set meets
  `Z(χ)(F)` inside the given subgroup.

## Dependencies on classification modules

The dependencies below were checked at Library commit
`20200b7e8cbaed9d5318c8f709fc813e536a81d4` on 29 November 2026. The check
traversed declarations, not imports. It started from
`dynamicJacquetFiniteLength` and repeatedly expanded each reached constant
defined in a module under `Langlands`, using `Lean.ConstantInfo.getUsedConstantsAsSet`,
which covers types and values. Constants from Lean and Mathlib were not
expanded. Each constant was placed in its module with
`Environment.getModuleIdxFor?`.

- The traversal reached 91,851 constants in 7,383 modules under `Langlands`.
  Of these, 1,862 constants in 240 modules are under `Langlands.Representation`.
- No reached constant is in a module under
  `Langlands.Representation.LanglandsClassification`.
- Exactly seven reached constants are in modules under
  `Langlands.Representation.Classification`:

| Module | Constants |
| --- | --- |
| `Langlands.Representation.Classification.FiniteLengthProof` | `Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff`, `Langlands.FiniteLengthAssembly.length_comp_surjective` |
| `Langlands.Representation.Classification.SupercuspidalSupport` | `Langlands.SmoothRep.isSubquotient_iff_exists` and its generated `isSubquotient_iff_exists.match_1_1`, `Langlands.SmoothRep.IsSubrepresentation.isSubquotient`, `Langlands.SmoothRep.IsQuotient.isSubquotient`, `Langlands.SmoothRep.hom_hom_surjective` |

The first two are reached through `dynamicLevi_hasFiniteLength_of_admissible_finite`.
The other five are reached through `SmoothRep.rationalHoweJointAssembly`, the
proof of Howe's criterion: through `Langlands.compactOpenDetectionConsequences`,
and through `Langlands.rationalLeviJacquetFixedVectorDetection` →
`Langlands.smoothSubquotientTransitivity`. All seven are generic in the acting
group or monoid. The first two show that pulling back along a surjective
homomorphism does not change module length. The others describe a subquotient
as an injection followed by a surjection, include subrepresentations and
quotients among subquotients, and show that the underlying map of an
isomorphism is surjective. The traversal reaches no GL-specific
classification result: neither GL finite length, nor supercuspidal support for
GL, nor segments and multisegments. The import closure is larger than the
traversal. Importing a module does not make its declarations dependencies.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026 (source id
`renard-2026-representations-groupes-reductifs-padiques`), VI.6.4, printed
p. 179 (PDF p. 185): `r^G_P` preserves finite length "as a consequence of Howe's
theorem VI.6.3, of Theorem VI.1.3 and of the Corollaire of VI.6.1". VI.6.3 is
on printed pp. 178–179, the Corollaire of VI.6.1 on printed p. 176, and VI.1.3
on printed p. 136. The Lean proof follows this argument for the parabolics
`P(χ)` of cocharacters. It uses both directions of VI.6.3: finite length gives
admissibility on `G(F)`, and finite type with admissibility gives finite length
on the Levi.

Renard proves VI.6.1 (printed p. 176) using two things: compact open subgroups
`K` with an Iwahori decomposition along `P` (V.5.2), and an element `t` of the
strictly dominant part `C_A^{++}` of the split component. In that proof the
inverse conjugates `t^{-m} K_{N̄} t^m`, where `K_{N̄} = K ∩ N̄`, form a
neighbourhood basis of the identity in the opposite unipotent radical `N̄`
(citing V.5.2(iv), printed p. 123), and `t^{-1} K_{N̄} t ⊂ K_{N̄}` and
`t^{-1} K_M t = K_M`. By V.5.2(ii) and (iv), forward conjugation by `t`
contracts `K_N = K ∩ N` inside `N`. In the Lean proof these are the compact
open subgroups and the contracting element of `Jacquet.IsIwahoriContraction`,
with `N = U(χ)(F)`, `M = Z(χ)(F)` and `N̄ = U(χ⁻¹)(F)`. Its field `contract`
says that the inverse conjugates `g^{-s} (K ∩ N̄) g^s` eventually lie in every
open subgroup, its fields `lower` and `levi` say that conjugation by `g⁻¹` maps
`K ∩ N̄` and `K ∩ M` into themselves, and its fields `upper` and `exhaust`
concern forward conjugation on `N`. For `P(χ)` these data come from
`dynamic_hasIwahoriContractionBasis`,
which uses a contracting point of `Z(χ)(F)` and the open-cell neighbourhoods of
the identity.

The proof adds no mathematical input beyond the theorems of the Library named
above.
