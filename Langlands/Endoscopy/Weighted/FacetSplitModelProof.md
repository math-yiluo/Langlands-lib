# The rank bound of split charts

The module `Langlands.Endoscopy.Weighted.FacetSplitModelProof` proves
`Facet.SplitChartRankStatement` (module
`Langlands.Endoscopy.Weighted.FacetSplitSubsystem`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.splitChartRank`.

## Statement

Let `k` be a field, `k̄ = AlgebraicClosure k`, `D` a based root datum with
character lattice `D.X`, and `S : SplitChart R k` split coordinates over `k` for
a set `R` of roots of `D`. Then the split rank of the base change of `S.G` to
`k̄` is at most `Module.finrank ℤ D.X`.

The proof gives equality: the split rank is exactly `Module.finrank ℤ D.X`.

## Proof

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
