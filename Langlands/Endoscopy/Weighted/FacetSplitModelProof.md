# The word model and the rank bound of split charts

The module `Langlands.Endoscopy.Weighted.FacetSplitModelProof` proves two
statements of the module `Langlands.Endoscopy.Weighted.FacetSplitSubsystem`:

- `Facet.SplitWordModelStatement`, as the theorem
  `Langlands.Endoscopy.Weighted.Facet.splitWordModel`;
- `Facet.SplitChartRankStatement`, as the theorem
  `Langlands.Endoscopy.Weighted.Facet.splitChartRank`.

## The word model

### Statement

Let `k` be a finite field and `F` a nonarchimedean local field with frames
`A : FieldFrame k F`, `B : TameFrame A` and a tame grading `P : TameGrading B`.
Let `D` be a based root datum with root sets `W` and `R`, `C : Chart R P` a
chart, and `w : Words W` a system of words. If `C` is normalized by `w`
(`C.NormalizedBy w`), then there is a split chart `M : SplitChart W k` over the
residue field whose root vectors are the word vectors of `w` (`M.FromWords w`)
and which is rational over `k` (`M.Rational`).

### Proof

`C.NormalizedBy w` provides a chart `M₀ : Chart W P` with `M₀.FromWords w`. The
proof uses only this chart, not the restriction to `C`.

1. `SplitWordModel.chart_root_eq_reflectionWord` (module
   `Langlands.Endoscopy.Weighted.FacetSplitWordData`) shows that every root of
   `W` is the reflection word of its word applied to the root of its starting
   simple root.
2. `M₀.FromWords w` contains a matching `b` of the base of the words with the
   simple roots of the split pinning of `M₀` (over the separable closure of
   `F`), compatible with the Levi coordinates `M₀.L`. Then
   `SplitWordModel.exists_splitPinning` (module
   `Langlands.Endoscopy.Weighted.FacetSplitWordModel`) gives a split pinning
   `q` of a connected reductive group over `k`, with Levi coordinates for `W`
   and a compatible matching `b'`.
3. `SplitWordModel.exists_splitChart` (same module), applied to `q`, its Levi
   coordinates, `b'` and the identity of step 1, gives the rational split chart
   over `k` built from the words.

The supporting modules are `Langlands.Endoscopy.Weighted.FacetSplitRootMaps`
(Kostant root maps from normalized simple-root parametrizations, in every
characteristic), `Langlands.Endoscopy.Weighted.FacetSplitRootMapsBaseChange`
(their scalar extension to an algebraic extension field),
`Langlands.Endoscopy.Weighted.FacetSplitWordData` and
`Langlands.Endoscopy.Weighted.FacetSplitWordModel`. Their pages describe the
constructions.

## The rank bound

### Statement

Let `k` be a field, `k̄ = AlgebraicClosure k`, `D` a based root datum with
character lattice `D.X`, and `S : SplitChart R k` split coordinates over `k` for
a set `R` of roots of `D`. Then the split rank of the base change of `S.G` to
`k̄` is at most `Module.finrank ℤ D.X`.

The proof gives equality: the split rank is exactly `Module.finrank ℤ D.X`.

### Proof

Write `q = S.p.toSplitPinning`. This is the split pinning of the base change of
`S.G` to `k̄` that the Galois pinning data `S.p` carry. Its torus `q.torus` is the
base change of the torus of `S.p`. It is a split torus (`q.isSplitTorus`) and a
maximal torus (`q.isMaximalTorus`), and the base change of `S.G` is connected
reductive (`q.isConnectedReductive`).

1. The split rank of a connected reductive group with a split maximal torus is
   the dimension of the Lie algebra of that torus
   (`Langlands.GroupScheme.splitRank_eq_torusDimension_of_split_maximalTorus`,
   module `Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap`). Applied to
   the inclusion `q.inclusion`, it gives
   `splitRank = Lie.dimension q.torus.toGrp`.
2. For a split torus, the rank of the character lattice equals the dimension
   of the Lie algebra (`Langlands.GroupScheme.IsSplitTorus.finrank_characterLattice_eq_lieDimension`,
   module `Langlands.GroupScheme.Lie.DynamicPointCount`). Hence
   `Lie.dimension q.torus.toGrp = Module.finrank ℤ (characterLattice q.torus)`.
3. The Levi coordinates `S.L : LeviCoordinates q D R` include a `ℤ`-linear
   isomorphism `S.L.weight : D.X ≃ₗ[ℤ] characterLattice q.torus`. Linear
   isomorphisms preserve finite rank (`LinearEquiv.finrank_eq`), so
   `Module.finrank ℤ (characterLattice q.torus) = Module.finrank ℤ D.X`.

After these three rewrites the goal is `Module.finrank ℤ D.X ≤ Module.finrank ℤ D.X`
in `ℕ∞`, and the rewriting tactic closes it by reflexivity.

The module also declares a local instance: the base change of an affine group
scheme over `k` to `k̄` is affine over `Spec k̄`. This is the pullback of an
affine morphism. The split pinning of the base change and its Lie algebras need
this instance.
