# Star-closed polar realizations of archimedean point groups

Module `Langlands.Global.InfiniteAdelicStarPolarRealization` (namespace `Langlands.Global`)
realizes the archimedean point groups of a connected reductive group over a number field as
star-closed polar groups of complex matrices (`Langlands.Group.StarPolarCyclic.IsStarPolar`).

## Statements

Let `F` be a number field and `G` a connected reductive group scheme over `Spec F`
(`IsConnectedReductive G`).

- `InfinitePlaceGroupPoints.exists_starPolar_realization G hG v`: for an infinite place `v`, there
  are `d` and a homomorphism `φ : InfinitePlaceGroupPoints F G v →* Matrix (Fin d) (Fin d) ℂ` that
  is a topological embedding and whose range is a star-closed polar group. Here
  `InfinitePlaceGroupPoints F G v` is `G(F_v)`, the points with values in the completion
  `v.Completion`.
- `InfiniteAdelicGroupPoints.exists_starPolar_realization G hG` (assuming `IsAffine G.X.left`):
  there are a finite type `J` (with decidable equality) and a homomorphism
  `ρ : InfiniteAdelicGroupPoints F G →* Matrix J J ℂ` that is a topological embedding and whose
  range is a star-closed polar group. Here `InfiniteAdelicGroupPoints F G` is `G(F_∞)`, the points
  with values in the infinite adele ring.

## Proof

At one place `v`: the completion `v.Completion` is `ℝ` or `ℂ` as an `RCLike` field
(`v.completion_isRCLikeNormedField`), and the base change `Gv` of `G` to it is connected reductive
(`isConnectedReductive_completionBaseChange`). The Library's
`SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement` gives a closed matrix
representation `ρ` of `Gv` whose image is stable under conjugate transpose. Composing its
matrix map `ρ.affineMatrix` with the topological group isomorphism
`completionBaseChangeHomeomorph F G v` from `G(F_v)` to the points of `Gv` gives a closed
embedding `f` into `GL_d(v.Completion)`. Stability under conjugate transpose is inherited, and the
polar factors come from the Library's `exists_affineUnitary_right_quotient_posDef`: every point
`x` has a point `a` with unitary image such that `x a⁻¹` has positive definite image. The
complexification `complexMatrixHom f` of `Langlands.Group.StarPolarRealization` is then a
topological embedding with star-closed polar range (`isEmbedding_complexMatrixHom`,
`isStarPolar_range_complexMatrixHom`).

For `G(F_∞)`: choose such realizations `φ v` at all infinite places and take their block-diagonal
sum `blockHom φ`, indexed by `Σ v, Fin (d v)`, composed with the topological group isomorphism
`InfiniteAdelicGroupPoints.completions F G` from `G(F_∞)` to `∏_{v | ∞} G(F_v)`. It is an embedding
(`isEmbedding_blockHom`), and its range is that of `blockHom φ`, which is star-closed polar
(`isStarPolar_range_blockHom`).

## Provenance

Derived content. Theorem 8.1 of A. W. Knapp, *Representation theory of semisimple groups: an
overview based on examples*, Princeton Mathematical Series 36 (1986), printed p. 205 (PDF
p. 219), registered `knapp-1986-representation-theory-semisimple-groups`, is stated for linear
connected reductive groups. This module supplies the corresponding linear realization of
`G(F_∞)` with the polar properties used in
`Langlands.Representation.Archimedean.StarPolarIsotypicIdentity`.
