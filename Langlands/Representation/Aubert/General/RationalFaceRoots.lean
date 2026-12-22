import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction
import Langlands.Representation.Aubert.General.RationalLeviCuspidalityTransportProof
import Langlands.GroupScheme.Dynamic.LieProof

/-! # Intrinsic standard Levi terms in ambient coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hG : IsConnectedReductive G)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (K : Finset (SimpleRoot i ν))

variable [hLaff : IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]

include hG hi hν in
theorem faceLevi_simple : simpleRelativeRoots (Standard.leviTorusHom i ν (rootSet i ν K)) ν = rootSet i ν K :=
  (standardLeviStandardFamilies dynamicLie standardCocharacter k G hG T i hi ν hν
    (rootSet i ν K) (rootSet_subset i ν K) (Standard.leviScheme i ν (rootSet i ν K))
    (aubertLeviScheme_isConnectedReductive hG i ν hi hν K) (Standard.leviHom i ν (rootSet i ν K))
    (Standard.isRepresentedBy_leviHom i ν (rootSet i ν K))
    (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν K))).1

/-- Identify the actual simple roots of the standard Levi scheme with the
retained subset of ambient simple roots, preserving their characters. -/
def faceLeviRootEquiv : SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν ≃ K :=
  leviSimpleRootEquivOfEq i (Standard.leviTorusHom i ν (rootSet i ν K)) ν K (faceLevi_simple i ν hG hi hν K)

variable [TopologicalSpace k]
local instance ambientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance ambientTopology : TopologicalSpace (rationalPoints G) := pointTopology
local instance leviPointAffine : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left := isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
local instance leviTopology : TopologicalSpace (rationalPoints (Standard.leviScheme i ν (rootSet i ν K))) := pointTopology

/-- In the rational point chart, the intrinsic parabolic and its radical are
exactly the restrictions of their ambient counterparts. -/
theorem faceLevi_mem (I : Finset (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)) (z : rationalPoints (Standard.leviScheme i ν (rootSet i ν K))) :
    let J := leviIndex K (I.map (faceLeviRootEquiv i ν hG hi hν K).toEmbedding)
    (z ∈ parabolic (Standard.leviTorusHom i ν (rootSet i ν K)) ν I ↔
      (leviRationalPointHomeomorph i ν K z : rationalPoints G) ∈ parabolic i ν J) ∧
    (z ∈ unipotent (Standard.leviTorusHom i ν (rootSet i ν K)) ν I ↔
      (leviRationalPointHomeomorph i ν K z : rationalPoints G) ∈ unipotent i ν J) := by
  intro J
  have hI := (rootSet_subset (Standard.leviTorusHom i ν (rootSet i ν K)) ν I).trans (faceLevi_simple i ν hG hi hν K).subset
  have hset : rootSet i ν J = rootSet (Standard.leviTorusHom i ν (rootSet i ν K)) ν I :=
    rootSet_leviIndex_map_leviSimpleRootEquivOfEq i (Standard.leviTorusHom i ν (rootSet i ν K)) ν K (faceLevi_simple i ν hG hi hν K) I
  have hfamilies := (standardLeviStandardFamilies dynamicLie standardCocharacter k G hG T i hi ν hν
    (rootSet i ν K) (rootSet_subset i ν K) (Standard.leviScheme i ν (rootSet i ν K))
    (aubertLeviScheme_isConnectedReductive hG i ν hi hν K) (Standard.leviHom i ν (rootSet i ν K))
    (Standard.isRepresentedBy_leviHom i ν (rootSet i ν K))
    (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν K))).2.2 _ hI
  have hp : standardParabolic (Standard.leviTorusHom i ν (rootSet i ν K)) ν (rootSet (Standard.leviTorusHom i ν (rootSet i ν K)) ν I) =
      (standardParabolic i ν (rootSet i ν J)).comap (Standard.leviHom i ν (rootSet i ν K)) := by rw [hset]; exact hfamilies.1
  have hu : standardUnipotent (Standard.leviTorusHom i ν (rootSet i ν K)) ν (rootSet (Standard.leviTorusHom i ν (rootSet i ν K)) ν I) =
      (standardUnipotent i ν (rootSet i ν J)).comap (Standard.leviHom i ν (rootSet i ν K)) := by rw [hset]; exact hfamilies.2.2
  constructor
  · change z ∈ (standardParabolic (Standard.leviTorusHom i ν (rootSet i ν K)) ν (rootSet (Standard.leviTorusHom i ν (rootSet i ν K)) ν I)).rationalPoints ↔ _
    rw [hp]
    rfl
  · change z ∈ (standardUnipotent (Standard.leviTorusHom i ν (rootSet i ν K)) ν (rootSet (Standard.leviTorusHom i ν (rootSet i ν K)) ν I)).rationalPoints ↔ _
    rw [hu]
    rfl

end Langlands.Aubert.General.RationalPointFamily
