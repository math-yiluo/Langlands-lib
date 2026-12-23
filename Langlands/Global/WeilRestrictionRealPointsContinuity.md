# Continuity of the real points of a number-field Weil restriction

Let $F$ be a number field and $G$ an affine group scheme over $F$, locally of finite type. Let
$W = \operatorname{Res}_{F/\mathbb Q}G$ (`AffineWeil.groupScheme ℚ F G`). The module
`Langlands.Global.AdelicWeilRestrictionArchimedean` defines the group isomorphism
`AdelicWeilRestriction.realPointsEquiv F G` from the real points $W(\mathbb R)$ to the archimedean
points $G(F_\infty)$, where $F_\infty$ is `InfiniteAdeles F`. It is the composite of
$W(\mathbb R) \cong G(F \otimes_{\mathbb Q} \mathbb R)$ (`AffineWeil.pointsEquiv`) with the
isomorphism induced by `realTensorEquiv F : F ⊗[ℚ] ℝ ≃ₐ[F] InfiniteAdeles F`. This module proves
that the map is continuous.

## Topologies

- `realCommAlgTopology` puts the usual topology of $\mathbb R$ on `CommAlgCat.of (CommRingCat.of ℚ) ℝ`.
- `realPointsTopology H` gives the real points of a group scheme $H$ over $\mathbb Q$ the point
  topology `GroupScheme.affinePointsTopologicalSpace`. This is the coarsest topology for which
  evaluation of every coordinate function is continuous.

The target $G(F_\infty)$ carries the same kind of point topology, built from the topology of
`InfiniteAdeles F`.

## Results

- `continuous_weilCoordinate F G w`: for every element $w$ of the coordinate ring
  `WeilRestrictionFiniteType ℚ F (AffineCoordinateRing F G.X)` of $W$, evaluating a real point at
  $w$ is continuous. Real points are identified with real algebra points of the coordinate ring by
  `affinePointsRingPointHomeomorph` and `spectrumAlgebraPointHomeomorph`, and evaluation at $w$ is
  continuous there (`AlgPoint.continuous_eval`).
- `continuous_realTensorEquiv_lTensor F G z`: for $z \in F \otimes_{\mathbb Q} \mathcal O(W)$, the
  element of $F_\infty$ obtained by evaluating $z$ at a real point and applying `realTensorEquiv F`
  depends continuously on the point. The proof is by induction on $z$. On a pure tensor
  $b \otimes w$ the coordinate at an infinite place $v$ is $b$ times the image of the real number
  $w(p)$ under the embedding $\mathbb R \to F_v$ (`realTensorRingEquiv_tmul`), and that embedding
  is continuous (`PositiveRealIdeles.continuous_realEmbedding`).
- `continuous_realPointsEquiv F G`: `realPointsEquiv F G` is continuous. By
  `GroupScheme.continuous_affinePoints_iff` it is enough that each coordinate $a$ of the image is
  continuous. By `AffineWeil.pointsEquiv_coordinates` that coordinate is the previous function,
  evaluated at the universal point
  `WeilRestrictionFiniteType.universalPoint ℚ F (AffineCoordinateRing F G.X) a`.
