# Proof of the reduction of the derived dimension comparison

`Langlands.Endoscopy.Global.Realization.derivedDimensionReduction` proves
`Langlands.Endoscopy.Global.Realization.DerivedDimensionReductionStatement` of the module
`Langlands.Endoscopy.Global.DerivedDimensionReduction`. Assume five results:

1. `Stabilization.StandardModel.MatrixMaximalTorusConjugacyStatement` (maximal tori of a
   connected algebraic subgroup of `GL_n(ℂ)` are conjugate);
2. `GroupScheme.DerivedLieDimensionCorootStatement.{0, 0}` (the dimension of the derived
   group is the number of roots plus the rank of the coroot lattice);
3. `Stabilization.StandardModel.SemisimpleCentralizerTorusCentralizerStatement`;
4. `Stabilization.StandardModel.MatrixRootSubgroupGenerationStatement`;
5. `Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement`.

Then `Realization.DerivedDimensionStatement` holds over every number field `F`. For a setting
`S`, a datum `D`, a realization `R` and a component index `j`, the derived dimension of
`R.group` is at most that of `S.G.component j`, and equality gives
`Nonempty (S.twist.star.G ≅ R.group.G)`.

The mathematical argument is the one on the page of
`Langlands.Endoscopy.Global.DerivedDimensionReduction`, from Arthur's induction on
`dim G_der` in *A stable trace formula I*, §4. This page describes the Lean proof.

## Auxiliary results in the module

* `Langlands.Stabilization.Geometric.Component.derivedDimension_eq_of_localGroupIso`: take
  components `C`, `C'` over a number field and an isomorphism
  `ψ : LocalGroupIso C'.G C.G (barSpec F)` over `F̄`. Then
  `C.derivedDimension = C'.derivedDimension`. The inverse of
  `LocalGroupIso.baseChangeIsoEquiv` turns `ψ` into an isomorphism of group schemes between
  the base changes of `C'.G` and `C.G` along `(barSpec F).hom`. Over a field, the derived
  subgroup commutes with base change (`derivedSubgroup_baseChange_eq_of_field`). So the base
  changes of `C.d` and `C'.d` are derived subgroups (`IsDerivedSubgroup.baseChange_of_eq`),
  and `IsDerivedSubgroup.mapIso` gives an isomorphism between them. Their Lie dimensions are
  equal (`Lie.dimension_eq_of_iso`). Base change along a field extension does not change the
  Lie dimension of a smooth connected affine group
  (`SubgroupProductOrbit.lie_dimension_baseChange`). The derived subgroups are smooth,
  connected and affine by `CoverPreimage.derivedSubgroup_smooth_connected_affine`.
* `Realization.choice_lattice_free_finite`: for a choice `a : Choice F G` of maximal torus,
  the geometric cocharacter lattice `a.lattice (AlgebraicClosure F)` is free of finite rank
  over `ℤ`. The base change of a torus is a torus (`IsTorus.baseChange`), and over an
  algebraically closed field it is split
  (`RelativeTorus.IsTorus.isSplitTorus_of_isAlgClosed`). The lattice of a split torus is free
  of finite rank (`IsSplitTorus.free_finite_cocharacterLattice`).
* `Realization.derivedDimension_eq_dualRoots`: assume result 2. Let `C` be a component, let
  `M : DualModel F C.G L` be a dual model, and let `a : Choice F C.G`. Then the set of dual
  roots `{x | IsDualRoot a L (M.embed a) x}` is finite, and `C.derivedDimension` equals its
  cardinality plus the rank of the lattice it spans. The root-datum clause of
  `M.isDual a` gives a reduced root datum `P` of the geometric maximal torus, indexed by a
  finite type `J`, whose coroots are exactly the dual roots. Result 2 applied to the derived
  subgroup `C.d` and the torus `a.inclusion` gives `Nat.card J` plus the rank of the coroot
  span. Since `P.coroot` is injective, `Nat.card J` is the cardinality of its range.

## The main proof

Write `Ĝ = S.galoisL.dual`. Write `L'` for the matrix L-group
`⟨S.L.n, R.galoisGroup, R.connected⟩` of the realization, and `Ĝ' = L'.dual`.

1. *Inner forms.* `S.twist.compatible` provides a frame `f` of the enlarged multiple group.
   Its isomorphism `f.ψ none (some j)` over `F̄` goes from `(S.G.component j).G` to
   `S.twist.star.G`. The first auxiliary result reduces the goal to `S.twist.star` in place
   of `S.G.component j`.
2. *Dual roots.* Choose maximal tori `a` of `S.twist.star.G` and `b` of `R.group.G`
   (`nonempty_choice`). Let `j₀ = S.dualModel.embed a` and `j₁ = R.dualModel.embed b`, and let
   `A` and `B` be the corresponding sets of dual roots, in `Ĝ` and `Ĝ'`. By
   `derivedDimension_eq_dualRoots`, the two derived dimensions are `|A| + rank ⟨A⟩` and
   `|B| + rank ⟨B⟩`.
3. *`Ĝ'` inside `Ĝ`.* `R.dual_eq` identifies `Ĝ'` with `D.datum.dual`. The field
   `D.datum.dual_eq` and `Setting.dual_eq_galois` identify it with the identity component of
   the centralizer of `s = D.datum.s` in `Ĝ`. Hence `Ĝ' ≤ Ĝ`. Since the twist of the untwisted
   L-group is `1`, `D.datum.s_mem` gives `s ∈ Ĝ`.
4. *The torus of `Ĝ'` is self-centralizing in `Ĝ`.* `DualRealization.isMatrixTorus_range`
   shows that the range of `j₁` is a matrix torus. That range lies in the identity component
   of the centralizer of `s`, and it is its own centralizer there (centralizer clause of
   `R.dualModel.isDual b`). Result 3, with `D.datum.semisimple`, `S.dualModel.algebraic` and
   the connectedness of `Ĝ`, shows that it is its own centralizer in `Ĝ`.
5. *Conjugating the tori.* `DualRealization.exists_latticeEquiv_of_conj_groups` with
   result 1 gives `y ∈ Ĝ` and an additive isomorphism `ℓ` from the lattice of `b` to that of
   `a`. Conjugation by `y` carries `j₁` to `j₀` through `ℓ`. By
   `DualRealization.isDualRoot_of_conj`, `ℓ` maps every dual root of `Ĝ'` for `j₁` into `A`,
   and every dual root of `Ĝ` for `j₁` into `A` as well.
6. *The inequality.* Since `ℓ '' B ⊆ A` and `A` is finite, `|B| ≤ |A|`. The span of
   `ℓ '' B` is the image of the span of `B` under `ℓ` (`Submodule.map_span`), so it has the
   same rank, which is at most `rank ⟨A⟩` (`Submodule.finrank_mono`). Adding the two
   inequalities gives the first claim.
7. *Equality: `Ĝ' = Ĝ`.* If the derived dimensions are equal, then both inequalities of
   step 6 are equalities, and `ℓ '' B = A` (`Set.eq_of_subset_of_ncard_le`). Result 4 applies
   to `G = Ĝ`, `H = Ĝ'` and the torus embedding `j₁`. It needs `S.dualModel.reductive`, the
   diagonalization of `j₁`, step 4, and the following root condition. If `x` is a root of
   `Ĝ` for `j₁`, then `ℓ x ∈ A = ℓ '' B` by step 5, so `x ∈ B` because `ℓ` is injective.
   Hence `Ĝ' = Ĝ`, and also `D.datum.dual = Ĝ`.
8. *Equality: `G* ≅ G'`.* Apply result 5 to `S.twist.star.G` and `R.group.G`. Both are
   quasi-split (`S.twist.quasiSplit`, `R.quasiSplit`). Use the dual models `S.dualModel`
   and `R.dualModel`, the equality of duals from step 7, and the dense subset
   `Set.range S.projection` (`S.dense`). For `σ = S.projection w`, the splitting
   `D.datum.split` gives `c w ∈ D.datum.group` over `w`. Its matrix `(c w).1` lies over `σ` in
   the Galois form of the L-group, by `D.datum.le` and the definition of
   `MatrixLGroup.weilPullback`. `R.outer` gives `g'` over `σ` in `R.galoisGroup` and
   `h ∈ D.datum.dual = Ĝ` such that conjugation by `(c w).1` agrees with conjugation by
   `g' * h` on `Ĝ`.
