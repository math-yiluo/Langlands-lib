import Langlands.Stabilization.Geometric.Descent.ConjugateCoordinates
import Langlands.Stabilization.Geometric.Descent.CentralUnits
import Langlands.Stabilization.Geometric.Descent.StableTranslation
import Langlands.GroupScheme.AffinePointFiniteCoordinates

/-! # Compact containment of geometrically conjugate rational points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints
open Langlands.AlgebraicGeometry.PointTopology
open TwistedElliptic (geometricPoint)

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {x y : rationalPoints G}

namespace ConjugateCoordinates

variable [IsAffine G.X.left]

/-- Evaluate a tuple of regular coordinates at a completion. -/
def evaluate {n : ℕ} (a : Fin n → AffineCoordinateRing F G.X) (v : Place F)
    (z : PlaceGroupPoints F G v) : Fin n → placeCompletion F v :=
  fun i => G.affinePointEvaluation (placeCompletion F v) z (a i)

theorem powers (h : IsConj (geometricPoint x) (geometricPoint y))
    (a : AffineCoordinateRing F G.X) : ∃ b : AffineCoordinateRing F G.X,
    ∀ (m : ℤ) (v : Place F),
      G.affinePointEvaluation (placeCompletion F v) (localSection y v ^ m) a =
      G.affinePointEvaluation (placeCompletion F v) (localSection x v ^ m) b := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain ⟨b, hb⟩ := exists_regular g a
  refine ⟨b, fun m v => ?_⟩
  have he : MulAut.conj g (geometricPoint x) = geometricPoint y := hg
  have hp : MulAut.conj g (geometricPoint x ^ m) = geometricPoint y ^ m := by
    rw [map_zpow, he]
  have hr := hb (rationalCoeffEquiv F G x ^ m) (rationalCoeffEquiv F G y ^ m) (by
    rw [map_zpow, map_zpow]
    exact hp)
  rw [GaloisPoint.coordinates_apply, GaloisPoint.coordinates_apply] at hr
  unfold localSection
  rw [← map_zpow (atPlace F G v), ← map_zpow (atPlace F G v),
    atPlace_evaluation, atPlace_evaluation, ← map_zpow (rational F G), ← map_zpow (rational F G),
    rational, affinePointEvaluation_map, affinePointEvaluation_map, hr]

variable [LocallyOfFiniteType G.X.hom]

/-- The integer powers of the second point lie in the preimage of a compact
coordinate image of a compact subgroup containing the first point. -/
theorem compact_powers (h : IsConj (geometricPoint x) (geometricPoint y)) (v : Place F)
    (U : Subgroup (PlaceGroupPoints F G v)) (hu : IsCompact (U : Set (PlaceGroupPoints F G v)))
    (hx : localSection x v ∈ U) :
    IsCompact ((Subgroup.zpowers (localSection y v)).topologicalClosure :
      Set (PlaceGroupPoints F G v)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := AffineCoordinateRing F G.X)
  let a : Fin s.card → AffineCoordinateRing F G.X := fun j => (s.equivFin.symm j).val
  have ha : Set.range a = (s : Set _) := by
    ext t
    constructor
    · rintro ⟨j, rfl⟩
      exact (s.equivFin.symm j).property
    · intro ht
      exact ⟨s.equivFin ⟨t, ht⟩, by simp [a]⟩
  have hc : Topology.IsClosedEmbedding (evaluate a v) := by
    apply G.isClosedEmbedding_affinePointFiniteEvaluation (placeCompletion F v) s.card a
    rw [ha]
    exact hs
  choose b hb using fun i => powers h (a i)
  have hb' : Continuous (evaluate b v) := continuous_pi fun i =>
    G.continuous_affinePointEvaluation (placeCompletion F v) (b i)
  apply (hc.isCompact_preimage (hu.image hb')).closure_of_subset
  intro z hz
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact ⟨_, U.zpow_mem hx m, funext fun i => (hb i m v).symm⟩

end ConjugateCoordinates

theorem BoundedOutside.geometric (hx : BoundedOutside S x) (hG : IsConnectedReductive G)
    (h : IsConj (geometricPoint x) (geometricPoint y)) : BoundedOutside S y := by
  let := hG.isAffineHom
  let := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro v hv
  obtain ⟨U, hu, hxv⟩ := hx v hv
  exact ⟨_, ConjugateCoordinates.compact_powers h v U hu hxv,
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩

theorem StableConjugate.bounded_iff {hG : IsConnectedReductive G} (h : StableConjugate hG x y) :
    BoundedOutside S x ↔ BoundedOutside S y :=
  ⟨fun hx => hx.geometric hG h.geometric, fun hy => hy.geometric hG h.geometric.symm⟩

end Langlands.Stabilization.Geometric.Descent
