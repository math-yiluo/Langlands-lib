# Proof: the positive-depth consumer reduction

`Langlands.Geometry.Building.positiveDepthConsumerReduction` proves
`PositiveDepthConsumerReductionStatement.{u}` for an arbitrary universe `u`. That statement, in
`Langlands.Geometry.Building.PositiveDepth.Statement`, is the implication

```lean
MinimalCongruentMoyPrasadIsomorphismStatement.{u} → MoyPrasadLieSpanStatement.{u} →
  MoyPrasadLiePeriodicStatement.{u} → MoyPrasadLieLeftContinuityStatement.{u} →
    PositiveDepthConsumerStatement.{u}
```

The theorem proves the implication only. The four antecedents are hypotheses, named `hIso`,
`hSpan`, `hPer` and `hLC` below, and the proof assumes nothing else about them. Of `hPer` it uses
only the second component, `(P.positiveDepthLieData hZ hU hP).IsPeriodic`.

Notation: `P_{x,r} = P.positiveDepthGroup x r`, `P_{x,r+} = P.positiveDepthGroupPlus x r`,
`𝔤_{x,r} = P.positiveDepthLie hG hP x r`, `𝔤_{x,r+} = P.positiveDepthLiePlus hG hP x r`,
`L = P.positiveDepthLieData hZ hU hP`, and `h₀ = minimalCongruentCentralizerOrder F G P`, the
order input with which the Definitions module builds `P_{x,r}` and `𝔤_{x,r}`.

## The implemented proof

### Generic lemmas

* `mem_biSup_gt_of_antitone_subgroup`: for an antitone family `f : ℝ≥0 → Subgroup Γ`,
  `g ∈ ⨆ s > r, f s` iff `g ∈ f s` for some `s > r`. The family `f s`, `s > r`, is directed
  (take `min s s'`), so `Subgroup.mem_iSup_of_directed` applies.
* `exists_le_of_fg_le_biSup_gt`: for an antitone family `f : ℝ≥0 → Submodule R M`, a finitely
  generated submodule `K ≤ ⨆ s > r, f s` lies in some `f s` with `s > r`. A finitely generated
  submodule is a compact element of the lattice of submodules (`Submodule.fg_iff_compact`), and
  the family is directed.
* `quotientTransportHom`, `quotientTransportEquiv`: for submodules `A, B, A', B'` of one module
  with `A = A'` and `B = B'` as sets, the identity on representatives induces
  `A ⧸ (B ∩ A) ≃+ A' ⧸ (B' ∩ A')`. The map `X ↦ [X]` from `A` is surjective with kernel `B ∩ A`,
  and `HarishChandraSchwartz.quotientAddEquivOfKer` gives the isomorphism.
  `quotientTransportEquiv_mk` records, by `rfl`, that the class of `X` goes to the class of `X`.
* `LieFiltrationData.lieFiltrationPlusReal_coe`: at a non-negative index `r`,
  `L.lieFiltrationPlusReal x r` (the supremum over real `s > r`) equals `L.lieFiltrationPlus x r`
  (the supremum over `s ∈ ℝ≥0` with `s > r`). Every real `s > r` is non-negative, and
  `lieFiltrationReal_coe` identifies the two families on `ℝ≥0`.

### The groups `P_{x,r}`

The section makes two local instances: the underlying scheme of `G` is affine, and `G(F)` carries
`rationalPointTopology`. The smoothness of `G` (`P.isConnectedReductive.smooth`) makes `G(F)` a
topological group (`rationalPoint_isTopologicalGroup`).

* `positiveDepthGroup_antitone`, `isOpen_positiveDepthGroup`, `isCompact_positiveDepthGroup`:
  `s ↦ P_{x,s}` is decreasing, and each `P_{x,r}` is open and compact. These are
  `moyPrasad_antitone` (module `KPMoyPrasadFiltration`) and `isOpen_moyPrasad`,
  `isCompact_moyPrasad` (module `MoyPrasadTopology`) for the minimal congruent centralizer
  filtration, with `hP` and `minimalCongruentCentralizerOpen`.
* `finite_quotient_positiveDepthGroup`: `P_{x,r} ⧸ (P_{x,s} ∩ P_{x,r})` is finite, because
  `P_{x,s} ∩ P_{x,r}` is an open subgroup of the compact group `P_{x,r}`
  (`Subgroup.quotient_finite_of_isOpen`).
* `exists_positiveDepthGroupPlus_le`: `P_{x,r+} ≤ P_{x,s}` for some `s > r`. By the first generic
  lemma `P_{x,r+} = ⋃_{s > r} P_{x,s}`. It contains the open subgroup `P_{x,r+1}`, so it is open,
  hence closed. It lies in the compact `P_{x,r}`, so it is compact. Its cover by the directed
  family of open sets `P_{x,s}`, `s > r`, has a single member containing it
  (`IsCompact.elim_directed_cover`).
* `positiveDepthGroup_le_positiveDepthGroupPlus`: `P_{x,s} ≤ P_{x,r+}` for `r < s`.

### Parts (a) and (c): `positiveDepth_quotient`

Fix `0 < r ≤ s` and an alternative of KP §13.5. Then `hIso F G P hG hP h₀ x r s` gives a
surjective `φ : P_{x,r} →* Multiplicative (𝔤_{x,r}/𝔤_{x,s})` with kernel
`N = P_{x,s} ∩ P_{x,r}`. Hence:

* `N` is normal, as a kernel;
* `e = quotientMulEquivOfKer φ hφ hker : P_{x,r} ⧸ N ≃* Multiplicative (𝔤_{x,r}/𝔤_{x,s})`, with
  `e [g] = φ g` by `rfl`;
* `P_{x,r} ⧸ N` is commutative: `e` is injective and its target is commutative;
* `P_{x,r} ⧸ N` is finite by `finite_quotient_positiveDepthGroup`; `𝔤_{x,r}/𝔤_{x,s}` is finite and
  of the same cardinality, through `e`;
* `T = characterPullbackEquiv φ hφ hker` is the isomorphism of character groups, with
  `T ψ g = ψ (φ g)` by `rfl`.

### The lattices `𝔤_{x,r}`

* `positiveDepthLie_eq_lieFiltration`: `𝔤_{x,t} = L.lieFiltration x t`. This is `hSpan` at the
  order inputs `minimalCongruentOrder` and `h₀`. `positiveDepthLieData` is defined with
  `minimalCongruentOrder`.
* `positiveDepthLiePlus_eq_lieFiltrationPlus`: hence `𝔤_{x,r+} = L.lieFiltrationPlus x r`,
  term by term in the supremum.
* `positiveDepthLie_antitone`: hence `t ↦ 𝔤_{x,t}` is decreasing, by `lieFiltration_antitone`.
* `exists_positiveDepthLiePlus_le`: `𝔤_{x,r+} ≤ 𝔤_{x,s}` for some `s > r`. `𝔤_{x,r}` is a lattice
  (`moyPrasadLie_isLattice`), so it is finitely generated over the noetherian ring `𝒪[F]`. Its
  submodule `𝔤_{x,r+}` is therefore finitely generated (`Submodule.FG.of_le`). The second generic
  lemma, applied to `K = 𝔤_{x,r+}` itself, gives `s`.
* `positiveDepthLie_le_positiveDepthLiePlus`: `𝔤_{x,s} ≤ 𝔤_{x,r+}` for `r < s`
  (`moyPrasadLie_le_moyPrasadLiePlus`).

### Choosing `s`: `exists_positiveDepthPlus_eq`

For `r > 0` there is `s > r` satisfying an alternative of KP §13.5 with `P_{x,r+} = P_{x,s}` and
`𝔤_{x,r+} = 𝔤_{x,s}`. Take `s₁` and `s₂` from the two "exists" lemmas above and put
`s = min (min s₁ s₂) (min (2r) (r + 1))`. Then `s > r` because `r > 0`.

* If `r ≤ 1`, the third alternative holds: `s ≤ 2r` and `2r = r + r ≤ r + 1`.
* If `r > 1`, the second alternative holds with `n = ⌊r⌋₊ ≥ 1` and `r₀ = r - n`, so `0 ≤ r₀ < 1`
  and `r = r₀ + n`. Then `s ≤ r + 1 ≤ r + n = r₀ + 2n`.

The equalities follow by antisymmetry. On one side, `P_{x,r+} ≤ P_{x,s₁} ≤ P_{x,s}` because
`s ≤ s₁`, and `𝔤_{x,r+} ≤ 𝔤_{x,s₂} ≤ 𝔤_{x,s}` because `s ≤ s₂`. On the other side,
`P_{x,s} ≤ P_{x,r+}` and `𝔤_{x,s} ≤ 𝔤_{x,r+}` because `s > r`.

### Parts (b) and (d): `positiveDepth_graded`

Fix `r > 0` and `hL : L.IsPeriodic`.

1. **The homomorphism `φ_r`.** Take `s` from `exists_positiveDepthPlus_eq`. Rewriting `P_{x,r+}`
   and `𝔤_{x,r+}` to `P_{x,s}` and `𝔤_{x,s}`, `hIso F G P hG hP h₀ x r s` gives a surjective
   `φ : P_{x,r} →* Multiplicative (𝔤_{x,r}/𝔤_{x,r+})` with kernel `N = P_{x,r+} ∩ P_{x,r}`. As in
   part (a), `N` is normal and `quotientMulEquivOfKer` gives the isomorphism of quotients.
2. **Real indices.** By `positiveDepthLie_eq_lieFiltration`, `neg_neg` and
   `lieFiltrationReal_coe`, `X ∈ 𝔤_{x,r} ↔ X ∈ L.lieFiltrationReal x (-(-r))`. By
   `positiveDepthLiePlus_eq_lieFiltrationPlus` and `lieFiltrationPlusReal_coe`,
   `X ∈ 𝔤_{x,r+} ↔ X ∈ L.lieFiltrationPlusReal x (-(-r))`. `quotientTransportEquiv` then gives
   `κ : 𝔤_{x,r}/𝔤_{x,r+} ≃+ L.gradedLie x (-(-r))`, the identity on representatives.
3. **The residue-field structure.** `L.lieFiltrationReal x (-(-r))` is `𝔤_{x,r}`, a lattice by
   `moyPrasadLie_isLattice`, hence a finite `𝒪[F]`-module. Under `hL`, the graded piece
   `W = L.gradedLie x (-(-r))` is an `𝓀[F]`-module (`gradedLieResidueModule`), compatibly with its
   `𝒪[F]`-module structure (`gradedLieResidue_isScalarTower`). `W` is a finite `𝒪[F]`-module as a
   quotient of a finite module, hence a finite-dimensional `𝓀[F]`-vector space
   (`Module.Finite.of_restrictScalars_finite`). With `n = finrank` and the basis
   `b = Module.finBasis 𝓀[F] W`, put `E = κ.trans b.equivFun`. For `Y = a • X` in `𝔤_{x,r}`,
   `κ [Y]` is the class of `a • X`, which is `a • κ [X]`. In `W`, `a` acts as its residue
   (`algebraMap_smul`, `IsLocalRing.ResidueField.algebraMap_eq`), and `b.equivFun` is
   `𝓀[F]`-linear. So `E [Y] = residue a • E [X]`.
4. **Left continuity.** `hLC F G P hG hP h₀ x r` gives `s₀ < r` with `𝔤_{x,u} = 𝔤_{x,r}` for
   `s₀ < u ≤ r`. Every real `u` in `(s₀, r]` is non-negative, and `lieFiltrationReal_coe` with
   `positiveDepthLie_eq_lieFiltration` turns this into
   `L.lieFiltrationReal x u ≤ L.lieFiltrationReal x r`. This is `L.IsLeftContinuousAt x (-(-r))`.
5. **The dual description.** Let `ψ` be a nontrivial additive character of `𝓀[F]`. The
   isomorphism `Λ = L.dualGradedLieLinearEquiv hL x (-r) hc` identifies `L.dualGradedLie x (-r)`
   with the `𝒪[F]`-linear maps `W → 𝓀[F]`; its instance argument is the lattice property of
   step 3. Define, for `Y` in the dual graded piece,
   `f Y = characterPullbackEquiv φ hφ hker ((ψ ∘ Λ Y) ∘ κ)`. Then `f` is a composite of four
   bijections: `Λ`; `λ ↦ ψ ∘ λ` (`bijective_compAddMonoidHom_linearMap`, using that
   `algebraMap 𝒪[F] 𝓀[F]` is the surjective residue map); `χ ↦ χ ∘ κ`
   (`bijective_compAddMonoidHom_addEquiv`); and `characterPullbackEquiv`. Take
   `e = Equiv.ofBijective f`. By definition `e (dualGradedLieProjection x (-r) Y)` sends `g` to
   `ψ (Λ (dualGradedLieProjection x (-r) Y) (κ (φ g)))`, and `dualGradedLieLinearEquiv_projection`
   rewrites `Λ (dualGradedLieProjection x (-r) Y)` as `L.gradedLieDualPairing hL x (-r) Y`.

### The reduction: `positiveDepthConsumerReduction`

After introducing the four hypotheses and the data `F`, `G`, `hG`, `hZ`, `hU`, `P`, `hP`, `x`,
the first conjunct is `positiveDepth_quotient`. For the second, `hL` is the second component of
`hPer F G P hG hZ hU minimalCongruentOrder hP h₀`, and the clause at each `r > 0` is
`positiveDepth_graded`.

## Dependencies

* `Langlands.Geometry.Building.PositiveDepth.Statement`: the target, the consumer statement,
  `MoyPrasadLieLeftContinuityStatement` and, through its imports, the Definitions module and the
  modules `KPLieFiltrationDual`, `KPLieGradedAction`, `KPLieGradedPairing` and
  `KPLieGradedResidue`.
* `Langlands.Geometry.Building.KPMoyPrasadLieLatticeStatements`: `MoyPrasadLieSpanStatement`,
  `MoyPrasadLiePeriodicStatement`, and through its imports `moyPrasadLie_isLattice` and
  `moyPrasadLie_le_moyPrasadLiePlus`.
* `Langlands.Geometry.Building.MoyPrasadTopology`: `isOpen_moyPrasad` and `isCompact_moyPrasad`,
  and through its imports `rationalPoint_isTopologicalGroup`
  (`Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups`).
* `Langlands.Geometry.Building.KPMinimalCongruentCentralizerOpenProof`:
  `minimalCongruentCentralizerOpen`.
* `Langlands.Group.CharacterAnnihilatorTransport`: `quotientMulEquivOfKer` (with its additive
  version), `characterPullbackEquiv`, `bijective_compAddMonoidHom_linearMap` and
  `bijective_compAddMonoidHom_addEquiv`.

`positiveDepthConsumerReduction` uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Provenance

Source: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`.

* Theorem 13.5.1 (1) (printed p. 474, PDF p. 505; proof to p. 476): under one of the conditions
  (1)–(3) of §13.5, an isomorphism of abelian groups `P_{x,r}/P_{x,s} → 𝔤_{x,r}/𝔤_{x,s}`. Here it
  enters as the hypothesis `hIso`.
* §13.3.1 (printed p. 470, PDF p. 501): the lattices `𝔤_{x,r}`, the relation
  `𝔤_{x,r+n} = 𝔪ⁿ 𝔤_{x,r}`, the extension to real `r`, `𝔤_{x,r+} = ⋃_{s>r} 𝔤_{x,s}` (convention
  of §1.6) and the dual lattices `𝔤*_{x,r}`. The Library's `LieFiltrationData` encodes these.
  The hypotheses `hPer` and `hLC` supply periodicity and left continuity.
* §13.3.3 (printed pp. 470–471, PDF pp. 501–502): `𝔤_{x,r}` is the `𝒪`-span of `𝔷_r` and of the
  `𝔲_ψ`, `ψ ∈ Ψ_{x,r}`. This is the hypothesis `hSpan`.
* §13.3.4 (printed p. 471, PDF p. 502): the graded pieces `𝔤_{x,r}/𝔤_{x,r+}` and
  `𝔤*_{x,r}/𝔤*_{x,r+}`.
* The opening of §13.6 (printed p. 478, PDF p. 509): Theorem 13.5.1 identifies `P_{x,r}/P_{x,r+}`
  with the `𝔣`-vector space `𝔤_{x,r}/𝔤_{x,r+}`.

KP do not spell out how Theorem 13.5.1 applies to `P_{x,r}/P_{x,r+}`. The proof here supplies
that step: `P_{x,r+}` and `𝔤_{x,r+}` equal `P_{x,s}` and `𝔤_{x,s}` for a suitable `s > r` within
alternative (2) or (3). For the groups this follows from compactness; for the lattices, from
finite generation over the noetherian ring `𝒪[F]`. The description of the characters of
`P_{x,r}/P_{x,r+}` through `𝔤*_{x,-r}/𝔤*_{x,(-r)+}` and a nontrivial character of `𝔣` combines
that identification with the duality of `KPLieGradedResidue` and the standard duality between a
finite-dimensional `𝔣`-vector space and its group of additive characters.
