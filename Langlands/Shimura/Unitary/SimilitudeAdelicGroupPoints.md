# The adelic points of the Harris similitude group scheme

Let `D : CentralSimpleUnitaryData E K A n` be the central simple algebra
data of `Langlands.Shimura.Unitary.CMData`: a CM extension `K/E` of a
totally real number field, a central simple `K`-algebra `A` of dimension
`n²` and an involution of the second kind. Restricting the involution to `ℚ` gives
`D.rationalInvolution`, an involution of the `ℚ`-algebra `A`, and its
similitude group `GG`, with points
`GG(S) = { (g, c) ∈ (S ⊗_ℚ A)ˣ × Sˣ : g σ(g) = c }`
over a commutative `ℚ`-algebra `S`. The Library carries two models of the
adelic points of `GG`:

* the group-scheme model `AdelicGroupPoints ℚ D.rationalGroupScheme`, the
  points of the affine group scheme `D.rationalGroupScheme` (built from the
  basis `D.rationalBasis` of `A` over `ℚ`) over the adele ring of `ℚ`, with
  the topology induced by regular functions; and
* the product model `D.AdelicPoints = GG(ℝ) × GG(𝔸_f)`
  (`Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions`), where
  each factor is a subspace of `(S ⊗_ℚ A)ˣ × Sˣ` with the module topology
  on `S ⊗_ℚ A`, and the rational points `GG(ℚ)` enter through the diagonal
  map `D.rationalDiagonal`.

This module identifies the two models as topological groups.

## Statements

* `RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv : ℝ ≃A[ℚ] InfiniteAdeles ℚ`.
  The rational infinite adeles are the product of the completions of `ℚ`
  at its infinite places. There is exactly one, and it is real, so the real
  embedding `infiniteRealAlgebraMap` (from
  `Langlands.Global.RealSplitTorusAdelicComparison`) is an isomorphism of
  topological `ℚ`-algebras. `infiniteRealAlgebraMap_apply_infinitePlace`
  computes its component at the infinite place as the standard isomorphism
  `ℝ ≅ ℚ_∞` (`AdelicWeilRestriction.realRatCompletion`).
* `AlgebraInvolution.basePointsEquiv σ : σ.similitudes ≃* σ.Points R`. For
  an involution `σ` of an `R`-algebra `A`, the similitudes of `A` are the
  points of the similitude group over `R` itself, by the diagonal map
  `a ↦ 1 ⊗ a` (`σ.diagonalPoints R`). The inverse is coefficient change
  along `R ⊗_R A ≅ A` (`Algebra.TensorProduct.lid`).
* `AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality`: the
  comparison `affinePointsEquiv` of group-scheme points with similitudes
  commutes with coefficient change.
* `D.rationalPointsEquiv : RationalGroupPoints ℚ D.rationalGroupScheme ≃* D.rationalInvolution.similitudes`:
  the rational points of the group scheme are the rational similitudes.
* `D.infiniteAdelicPointsContinuousEquiv` and
  `D.finiteAdelicPointsContinuousEquiv`: the group-scheme points over the
  infinite adeles and over the finite adeles of `ℚ`, with their
  regular-function topologies, are `GG(ℝ)` and `GG(𝔸_f)` as topological
  groups.
* `D.adelicPointsContinuousEquiv : AdelicGroupPoints ℚ D.rationalGroupScheme ≃ₜ* D.AdelicPoints`:
  the adelic points of the group scheme are `GG(ℝ) × GG(𝔸_f)` as
  topological groups. `adelicPointsContinuousEquiv_apply`, `_pair`,
  `_ofInfinite` and `_ofFinite` state that it is the product of the two
  factor isomorphisms.
* `adelicPointsContinuousEquiv_rational`: a rational point goes to
  `D.rationalDiagonal` of the corresponding rational similitude, and
  `map_rationalSubgroup_adelicPointsContinuousEquiv`: the image of the
  rational subgroup `AdelicGroupPoints.rationalSubgroup` is the range of
  `D.rationalDiagonal`.

The content is standard: the adelic points of an affine group over `ℚ`
are the restricted product of its local points, split as the real points
times the finite adelic points, with the rational points embedded
diagonally. The module supplies the comparison between the Library's two
formalizations of these objects for the group `GG`.

## Proof

The isomorphism `ℝ ≅ InfiniteAdeles ℚ` is bijective because the infinite
places of `ℚ` form a subsingleton containing `Rat.infinitePlace`, at
which the map is `realRatCompletion`. Continuity of the forward map is
`PositiveRealIdeles.continuous_infiniteRealEmbedding`; the inverse is
evaluation at the infinite place followed by the isometry
`InfinitePlace.Completion.isometryEquivRealOfIsReal`.

The factor isomorphisms compose the topological comparison
`SchemeModel.affinePointsContinuousEquiv` of
`Langlands.Shimura.Unitary.SimilitudeAffinePointTopology` (group-scheme
affine points over a topological `ℚ`-algebra `S` versus `σ.Points S`) at
`S = InfiniteAdeles ℚ` and `S = FiniteAdeles ℚ`. For the infinite factor
it is followed by the coefficient change `σ.pointsContinuousEquiv` along
`InfiniteAdeles ℚ ≅ ℝ` (`Langlands.Shimura.Unitary.PointsSplit`); this
uses that `A` is finite over `ℚ` (`D.finite_rat`). The full isomorphism is
`AdelicGroupPoints.split` (the adelic points are the product of their
infinite and finite factors, `Langlands.Global.AdelicGroupProduct`)
followed by the product of the two factor isomorphisms.

For rational points: the infinite and finite components of the adelic
point of a rational point `x` are its images under the composite
coefficient maps `ℚ → 𝔸 → ℚ_∞` and `ℚ → 𝔸 → 𝔸_f`
(`GroupScheme.affinePointMap_comp`). The comparison with similitudes
commutes with coefficient change (`affinePointsEquiv_naturality`), the
rational point `x` corresponds to the diagonal point over `ℚ` of
`D.rationalPointsEquiv x` (`rationalAffinePointsEquiv_rational`), and
coefficient change preserves diagonal points (`pointsMap_diagonalPoints`).
Hence both components are the diagonal points of the same rational
similitude, which is `D.rationalDiagonal (D.rationalPointsEquiv x)`. The
statement on the rational subgroup follows because `D.rationalPointsEquiv`
is bijective.
