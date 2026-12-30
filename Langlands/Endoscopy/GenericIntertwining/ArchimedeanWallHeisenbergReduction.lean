import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallReduced
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergCount

/-! # Principal reduction allowing multipliable roots -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open _root_.MeasureTheory Module
open scoped NNReal

namespace SmoothModel
open Wall WeylLift WeylLift.CompactLabel RefinementComparison

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {k r : ℝ≥0} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {D : WallSpectrum}

/-- Principal data for one wall, with rank-one models including multipliable roots on the refinement. -/
structure Wall.PrincipalReductionWithHeisenberg (B : RootBases S) (k : ℝ≥0) (w : WeylLift P Q)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (D : WallSpectrum) (H : P.splitPart) where
  inner : ParabolicPair P.zeroLevi
  τ : HilbertRepresentation.{v,d} inner.zeroLeviSubgroup
  unitary : τ.IsUnitary
  irreducible : τ.IsIrreducible
  x : inner.ComplexDual
  graph : PrincipalGraph P.zeroLevi σ (inner.normalizedInduction τ x)
  M : RootBases (P.refinement inner)
  vectors : Set.range B.vector ⊆ Set.range M.vector
  E : RootSpectrum (P.refinement inner)
  trace : E.TraceAxes
  roots : (k = 1 ∧ E.MixedRootsWithHeisenberg M (P.refinementCoefficient inner τ)) ∨
    (k = NNReal.sqrt 2 ∧ E.ComplexRoots M (P.refinementCoefficient inner τ))
  positions : E.MatchesPositions w x H D

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

namespace Wall.PrincipalReductionWithHeisenberg

variable (c : PrincipalReductionWithHeisenberg.{u,v,b,d} B k w σ D H)

theorem fine : k ≠ 0 ∧ c.E.CountsWalls ∧ c.E.WallTests c.M k (P.refinementCoefficient c.inner c.τ) := by
  have hi := refinement_irreducible (P := P) c.irreducible
  have hu := refinement_unitary (P := P) c.unitary
  rcases c.roots with ⟨hk, h⟩ | ⟨hk, h⟩
  · exact ⟨hk.symm ▸ one_ne_zero, h.counts, hk.symm ▸ h.wallTests c.trace hi hu⟩
  · exact ⟨by rw [hk]; positivity, h.counts, hk.symm ▸ h.wallTests c.trace hi hu⟩

include c in
theorem coordinates (hw : w.rep = 1) : D.coordinates = finrank ℝ w.reverseSpace := by
  obtain ⟨_, W, hW, he, _⟩ := commonGraph hw c.graph c.unitary c.irreducible
  exact c.positions.coordinates c.fine.2.1 hW ((hW.trans hw).symm ▸ R.maximalCompact.one_mem) he

include c in
set_option maxHeartbeats 1600000 in
theorem tests (a : WeylLift S P) (b : WeylLift S Q) (ha : a.rep = 1) (hb : b.rep = 1)
    (hw : w.rep = 1) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hH : H ≠ 0)
    {α : Dual ℝ P.splitPart} (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty)
    (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    HasLineTests w σ (B.rootVolume k b w) (B.rootVolume k a w.inverseLift) D H := by
  have hv : Set.range B.vector ⊆ Set.range c.M.outer.vector := by
    rw [RootBases.outer, RootBases.range_vector_coarsen]
    exact c.vectors
  rw [RootBases.rootVolume_of_vectors hv k b w (hb.trans hw.symm),
    RootBases.rootVolume_of_vectors hv k a (unitLift P) ha]
  exact c.graph.tests_of_positions hw hu hi c.unitary c.irreducible hH hd hn hl c.fine.1 c.trace
    c.fine.2.2 c.positions

end Wall.PrincipalReductionWithHeisenberg

namespace RootSpectrum

/-- One principal reduction per oriented adjacent wall, for the standard additive character. -/
def PrincipalWallsWithHeisenberg (F : RootSpectrum S) (B : RootBases S) (k : ℝ≥0)
    (π : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    let i := chamber X
    let j := chamber Y
    Nonempty (PrincipalReductionWithHeisenberg.{u,v,b,d} B k (i.lift.ratio j.lift) (i.lift.act π)
      (F.blocks α).standard (F.axisAt i α))

variable {F : RootSpectrum S} {π : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  (h : PrincipalWallsWithHeisenberg.{u,v,b,d} F B k π)

include h

theorem PrincipalWallsWithHeisenberg.counts : F.CountsWalls := by
  intro X Y α ha hw he
  obtain ⟨c⟩ := h X Y α ha hw he
  rw [← WallSpectrum.coordinates_standard]
  exact c.coordinates (chamber_ratio_rep X Y)

theorem PrincipalWallsWithHeisenberg.standardTests (ht : F.TraceAxes) (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    F.standard.WallTests B k π := by
  intro X Y α ha hw he
  obtain ⟨c⟩ := h X Y α ha hw he
  let i := chamber X
  let j := chamber Y
  obtain ⟨δ, hd, hl⟩ := F.traceAxis ht i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hn : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  exact c.tests i.lift j.lift rfl rfl (chamber_ratio_rep X Y) (i.lift.act_unitary hu)
    (i.lift.act_isIrreducible hi) (F.axisAt_ne i (((labeling S).chamber i).subset ha)) hd
    (inversions_nonempty (i := i) (j := j) ha hn) hl

theorem PrincipalWallsWithHeisenberg.volumeMatch
    (hs : ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (F.blocks α).terms, t.2.AtScale r) : F.VolumeMatch r := by
  intro X Y α ha hw he
  rw [(F.blocks α).volume_of_scale (hs α (((labeling S).chamber (chamber X)).subset ha)),
    h.counts X Y α ha hw he]

theorem PrincipalWallsWithHeisenberg.wallTests (ht : F.TraceAxes) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (hs : ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (F.blocks α).terms, t.2.AtScale r) :
    F.WallTests B (r * k) π :=
  F.changeCharacter ht (h.volumeMatch hs) (h.standardTests ht hi hu)

theorem PrincipalWallsWithHeisenberg.system (ht : F.TraceAxes) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (hs : ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (F.blocks α).terms, t.2.AtScale r)
    (hr : r * k ≠ 0) (hc : B.CartanPaired) : IntegralSystem (B.integral hr hi hu F.multiplier) :=
  F.system_of_tests B hr hi hu hc ht (h.wallTests ht hi hu hs)

end RootSpectrum
end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
