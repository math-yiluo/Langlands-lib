import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallAffine
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCount

/-! # Principal reduction of a system of walls to split and complex root homomorphisms -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open _root_.MeasureTheory Module
open scoped NNReal

namespace ArchimedeanFactors

/-- Change of additive character per real coordinate relative to the standard character. -/
def WallBlock.AtScale (r : ℝ≥0) : WallBlock → Prop
  | .real a _ _ _ => (r : ℝ) = Real.sqrt |a.val|
  | .complex a _ _ _ => (r : ℝ) ^ 2 = ‖a.val‖

theorem WallBlock.AtScale.volume {r : ℝ≥0} {b : WallBlock} (h : AtScale r b) :
    b.volumeRatio = (r : ℝ) ^ b.coordinates := by
  cases b with
  | real a => simp only [volumeRatio, coordinates, show (r : ℝ) = Real.sqrt |a.val| from h]
  | complex a => simp only [volumeRatio, coordinates, pow_mul, show (r : ℝ) ^ 2 = ‖a.val‖ from h]

theorem WallSpectrum.volume_of_scale {r : ℝ≥0} (D : WallSpectrum)
    (h : ∀ t ∈ D.terms, t.2.AtScale r) : D.volumeRatio = (r : ℝ) ^ D.coordinates := by
  obtain ⟨ts⟩ := D
  induction ts with
  | nil => simp [volumeRatio, coordinates]
  | cons t ts ih =>
    have ht := (h t List.mem_cons_self).volume
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [volumeRatio, coordinates, List.map_cons, List.sum_cons, List.prod_cons, pow_add] at hs ⊢
    rw [ht, hs]

end ArchimedeanFactors

namespace SmoothModel
open Wall WeylLift WeylLift.CompactLabel RefinementComparison

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {k r : ℝ≥0} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {D : WallSpectrum}

open Langlands.LinearLieGroup in
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace in
/-- The choice of enumeration of common root vectors has no effect on the quotient integral. -/
theorem RootBases.rootVolume_of_vectors {N : RootBases T} (h : Set.range B.vector ⊆ Set.range N.vector)
    (k : ℝ≥0) (a : WeylLift S Q) (b : WeylLift T Q) (ha : a.rep = b.rep)
    (w : WeylLift P Q) [MeasurableSpace w.domain] : B.rootVolume k a w = N.rootVolume k b w := by
  let : MeasurableSpace w.reverseSpace := borel _
  let : BorelSpace w.reverseSpace := ⟨rfl⟩
  have he : (B.inversionBasis a w).addHaar = (N.inversionBasis b w).addHaar := by
    apply RootBases.addHaar_eq_of_subset
    intro i
    obtain ⟨j, hj⟩ := (B.mem_inversionBasis a w _).mp (Set.mem_range_self i)
    obtain ⟨l, hl⟩ := h (Set.mem_range_self j)
    rw [N.mem_inversionBasis]
    exact ⟨l, by rw [hl, ← ha, hj]⟩
  rw [RootBases.rootVolume, RootBases.rootVolume, he]

/-- Principal data for one wall, with split real and complex rank-one models on the refinement. -/
structure Wall.PrincipalReduction (B : RootBases S) (k : ℝ≥0) (w : WeylLift P Q)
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
  roots : (k = 1 ∧ E.MixedRoots M (P.refinementCoefficient inner τ)) ∨
    (k = NNReal.sqrt 2 ∧ E.ComplexRoots M (P.refinementCoefficient inner τ))
  positions : E.MatchesPositions w x H D

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

namespace Wall.PrincipalReduction

variable (c : PrincipalReduction.{u,v,b,d} B k w σ D H)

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

end Wall.PrincipalReduction

namespace RootSpectrum

/-- One principal reduction per oriented adjacent wall, for the standard additive character. -/
def PrincipalWalls (F : RootSpectrum S) (B : RootBases S) (k : ℝ≥0)
    (π : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    let i := chamber X
    let j := chamber Y
    Nonempty (PrincipalReduction.{u,v,b,d} B k (i.lift.ratio j.lift) (i.lift.act π)
      (F.blocks α).standard (F.axisAt i α))

variable {F : RootSpectrum S} {π : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  (h : PrincipalWalls.{u,v,b,d} F B k π)

include h

theorem PrincipalWalls.counts : F.CountsWalls := by
  intro X Y α ha hw he
  obtain ⟨c⟩ := h X Y α ha hw he
  rw [← WallSpectrum.coordinates_standard]
  exact c.coordinates (chamber_ratio_rep X Y)

theorem PrincipalWalls.standardTests (ht : F.TraceAxes) (hi : π.IsIrreducible) (hu : π.IsUnitary) :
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

theorem PrincipalWalls.volumeMatch
    (hs : ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (F.blocks α).terms, t.2.AtScale r) : F.VolumeMatch r := by
  intro X Y α ha hw he
  rw [(F.blocks α).volume_of_scale (hs α (((labeling S).chamber (chamber X)).subset ha)),
    h.counts X Y α ha hw he]

theorem PrincipalWalls.wallTests (ht : F.TraceAxes) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (hs : ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (F.blocks α).terms, t.2.AtScale r) :
    F.WallTests B (r * k) π :=
  F.changeCharacter ht (h.volumeMatch hs) (h.standardTests ht hi hu)

theorem PrincipalWalls.system (ht : F.TraceAxes) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (hs : ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (F.blocks α).terms, t.2.AtScale r)
    (hr : r * k ≠ 0) (hc : B.CartanPaired) : IntegralSystem (B.integral hr hi hu F.multiplier) :=
  F.system_of_tests B hr hi hu hc ht (h.wallTests ht hi hu hs)

end RootSpectrum
end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
