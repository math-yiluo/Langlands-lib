# Isogenies of the stabilizers of matched regular points: proof

The module `Langlands.Endoscopy.Nonstandard.CentralizerIsogenyProof` proves

```lean
theorem centralizerIsogeny : CentralizerIsogenyStatement
```

(namespace `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization`),
the statement of `Langlands.Endoscopy.Nonstandard.UnitRealizationMasses`. The
bound is `N = 0`: no condition on the residue characteristic `p` beyond the
`p`-unit root scales of the triple is used.

## Helper results

- `isLieExponential_unique`: two rational points that are exponentials of the
  same Lie vector agree. A closed embedding into `GL_n`
  (`affineLinearEmbeddingStatement`) makes the matrix of a rational point
  determine it (`MatrixRepresentation.rationalMatrix_injective`), and the
  exponential series has a unique sum.
- `side_chart`: for a maximal torus `j : T → H` representing the centralizer of
  a rational vector `Y`, the point map of `j` is a topological isomorphism from
  `T(F)` onto the stabilizer of `Y` (`RationalLie.stabilizerStatement`), the Lie
  map of `j` is a topological isomorphism from the Lie algebra of `T` onto the
  centralizer of `Y` in the Lie algebra (it is injective with this image, by the
  private lemmas `TorusChart.equiv_range` and `TorusChart.range_commutant` of
  `Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof`), and `T` has a local
  exponential (`RationalLie.TorusChart.exists_chart`).
- `pin_isTorus`: the torus of a Galois pinning is a torus over `F`.
- `toralRegular_sepValues`: moving toral values along a field isomorphism keeps
  regularity.

## The proof

Let `T` be a nonstandard triple between `A` and `B`, `X` a regular toral
point, `Y`, `Z` rational points of the stable classes of `X` and of
`T.lieMap X`, and `e` an identification of centralizers with conjugators `g`,
`h` (`LeviTriple.IdentifiesCentralizers`). Write `p` for the residue
characteristic and fix `φ : Ω ≃ₐ[F] K` for the separable closure `Ω` of `F`
(`IsAlgClosure.equiv`).

1. **Tori.** `sep_torus` (module
   `Langlands.Endoscopy.Weighted.SplittingFieldChart`) gives maximal tori
   `j₁ : T₁ → A`, `j₂ : T₂ → B` representing the centralizers of `Y` and `Z`,
   identified over `Ω` with the pinned tori by `c₁`, `c₂` induced by the moved
   conjugators. The point `T.lieMap X` is regular by
   `LeviTriple.toralRegular_lieMap_iff`.
2. **Charts.** Use `jointCommonAction` on the finite group `JointImage A B φ`,
   the full Levi pair `fullLeviPair`, and `π = (jointAction A B φ).rangeRestrict`
   from [UnramifiedActionProof](UnramifiedActionProof.md). These constructions
   work without any condition on inertia. The lemma `pinnedChart_sep` from
   [SplittingFieldPinnedChart](../Weighted/SplittingFieldPinnedChart.md) and
   `sep_chart` give toral charts `e₁`, `e₂` of `T₁`, `T₂` at the moved values of
   `X` and of `T.lieMap X`. By `toralTransport_postcomp`, the moved value of
   `T.lieMap X` is the toral transport of the moved value of `X`.
3. **Compatible tori.** `toralCentralizers` gives `CompatibleTori T.j e₁ e₂`;
   the order of the Weyl group is a unit in characteristic zero.
4. **Good prime.** The coroot scales of the triple are `p`-units, so
   `latticeCompatible_of_coroots` (module
   `Langlands.Endoscopy.Nonstandard.RealizationBoundsProof`) and
   `padicComparison` give `GoodPrime T.j p`; the coroots span the cocharacter
   lattices because both groups are simply connected.
5. **Isogenies.** `torusRealization` gives `m` prime to `p` and
   `f : T₁ → T₂`, `f' : T₂ → T₁` with `RepresentsMultiple e₁ e₂ T.j.pull m f`
   and `f ≫ f' = m² • 𝟙`, `f' ≫ f = m² • 𝟙`. Transported through the
   stabilizer isomorphisms of `side_chart`, the point maps of `f` and `f'` are
   the continuous homomorphisms of the statement; their composites are the
   `m²`-th powers (`points_comp_power` of
   `Langlands.Ngo.Nonstandard.TorusHaarProof`), and `m²` and `m` are prime to
   `p`.
6. **Exponentials.** The open set `O` is the preimage, under the Lie
   isomorphism of `side_chart` for `T₁`, of the domain of the local exponential
   of `T₁`. For `V ∈ O` with Lie vector `v` of `T₁`, the point `exp(v)` maps to
   an exponential of `V` (`IsLieExponential.map`), hence is the given point `t`
   (`isLieExponential_unique`). Its image under `f` and `j₂` is an exponential
   of `j₂(df(v))`, and `target_target_multiple` (module
   `Langlands.Endoscopy.Weighted.SplittingFieldIsogeny`), applied to the toral
   point `U` of `V` given by the identification `e`, shows
   `j₂(df(v)) = m • e(V)`. So the statement holds with `k = m`.
