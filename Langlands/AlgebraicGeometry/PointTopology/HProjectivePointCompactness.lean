import Langlands.AlgebraicGeometry.PointTopology.NormedProjectiveCompactnessProof
import Langlands.AlgebraicGeometry.PointTopology.SchemeClosedPointProofs
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionTensorTopology
import Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange

/-! # Compact point spaces for schemes with a projective embedding -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.PointTopology

/-- The canonical point topology on a scheme closed in finite projective
space is compact over any locally compact nontrivially normed field of
values, with the specified scalar action of the base. -/
theorem compactSpace_schemePointTopology_of_isHProjective
    (R K : Type u) [CommRing R] [NontriviallyNormedField K] [LocallyCompactSpace K]
    [Algebra R K] (X : Over (Spec (CommRingCat.of R))) (hp : IsHProjective X.hom) :
    @CompactSpace (RingPoint R X K) (schemePointTopology R X K) := by
  let Y := ringBaseChange R K X
  have hy : IsHProjective Y.hom :=
    hp.of_isPullback (IsPullback.of_hasPullback X.hom (Spec.algebraMap R K))
  obtain ⟨n, j, hj, hj_base⟩ := hy
  let P := Over.mk (projectiveSpaceToSpec K n)
  let i : Y ⟶ P := Over.homMk j hj_base
  let : IsClosedImmersion i.left := hj
  let : TopologicalSpace (RingPoint K P K) := schemePointTopology K P K
  let : CompactSpace (RingPoint K P K) := normedProjectivePointCompactness_proof K n
  let : TopologicalSpace (RingPoint K Y K) := schemePointTopology K Y K
  let : CompactSpace (RingPoint K Y K) :=
    (isClosedEmbedding_schemeClosedPointMap K K i).compactSpace
  let : TopologicalSpace (RingPoint R X K) := schemePointTopology R X K
  exact (schemePointBaseChangeHomeomorph R K K X).symm.compactSpace

/-- A continuous equivalence from these projective points to a Hausdorff
space gives a homeomorphism with the same underlying equivalence. -/
def hProjectivePointHomeomorph
    (R K : Type u) [CommRing R] [NontriviallyNormedField K] [LocallyCompactSpace K]
    [Algebra R K] (X : Over (Spec (CommRingCat.of R))) (hp : IsHProjective X.hom)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] (e : RingPoint R X K ≃ Y)
    (he : Continuous[schemePointTopology R X K, inferInstance] e) :
    @Homeomorph (RingPoint R X K) Y (schemePointTopology R X K) inferInstance := by
  letI : TopologicalSpace (RingPoint R X K) := schemePointTopology R X K
  letI : CompactSpace (RingPoint R X K) := compactSpace_schemePointTopology_of_isHProjective R K X hp
  exact e.toHomeomorphOfContinuousClosed he he.isClosedMap

@[simp]
theorem hProjectivePointHomeomorph_apply
    (R K : Type u) [CommRing R] [NontriviallyNormedField K] [LocallyCompactSpace K]
    [Algebra R K] (X : Over (Spec (CommRingCat.of R))) (hp : IsHProjective X.hom)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] (e : RingPoint R X K ≃ Y)
    (he : Continuous[schemePointTopology R X K, inferInstance] e) (p : RingPoint R X K) :
    hProjectivePointHomeomorph R K X hp e he p = e p := rfl

end Langlands.AlgebraicGeometry.PointTopology
