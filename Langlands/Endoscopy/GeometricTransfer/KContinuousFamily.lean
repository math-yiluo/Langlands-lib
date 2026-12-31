import Langlands.Endoscopy.GeometricTransfer.KRestrictionLaws
import Langlands.Endoscopy.GeometricTransfer.KReconstruction
import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage

/-! # The continuous extended family from real transfer rows -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer Transfer.Archimedean KOrbital
open scoped RealStable

variable {K : MW.KSpace} {C : Data K} (Z : KDiagram C) (G : Layers Z.diagram)
  (R : ∀ e i, (C i).Rows (Z.upper e).E)

/-- Row data on the top and proper pairs, together with the geometry of every
occurrence. The lower matching equations are specified once per proper pair. -/
structure ParabolicRows where
  par : Transfer.Archimedean.ParabolicStatement.{0}
  auxiliary : AuxiliaryParabolicStatement.{0}
  lower : ∀ p, ∀ i : G.Fiber p, ∀ j, (Z.components p j).Rows (Z.stable i.val).E
  lowerTransfer : ∀ p i, ((Z.leviDiagram G p).rows (lower p) i).IsTransfer (Z.leviTransfer G p i)
  top : ∀ e, InvariantRows C (Z.upper e) (R e) (Z.aut (Z.top e))
  proper : ∀ p (i : G.Fiber p), InvariantRows (Z.components p) (Z.stable i.val) (lower p i) (Z.aut i.val)
  relevant : ∀ e r p (h : G.label (Z.pair e r) = some p),
    RelevantRows C (Z.components p) (Z.upper e) (Z.stable (Z.pair e r)) (R e)
      (lower p ⟨_, h⟩) par auxiliary (Z.constant p) (Z.restrict e r)
  irrelevant : ∀ e r, IrrelevantRows C (Z.upper e) (Z.auxiliary e r) (R e) (Z.auxRestrict e r)

/-- A continuous extension operator applied to the elliptic transfers. -/
def extendedTests (cov : Z.diagram.Covered) (L : ∀ e, I C →L[ℂ] (Z.upper e).SI) :
    I C →L[ℂ] Z.ExtendedTests := (Z.reconstruct cov).comp (Z.tests L)

variable {Z G R} {L : ∀ e, I C →L[ℂ] (Z.upper e).SI}

include G in
private theorem top_of_occurrence {i : Z.diagram.Plus} (a : Z.diagram.Occurrence i) (e : Z.E)
    (h : Z.top e = i) (y : Z.EllipticTests) :
    Z.occurrenceMap a y = (h ▸ y e : (Z.stable i).SI) := by
  cases a with
  | top d =>
    obtain rfl := Z.top.injective h
    rfl
  | levi d r => exact (G.proper d r ((G.top_iff _).mpr ⟨e, h⟩)).elim

namespace ParabolicRows
variable (A : Z.ParabolicRows G R) (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap)

include A ht in
/-- Every occurrence at a proper index reads the same transfer of a constant term. -/
theorem levi {i : Z.diagram.Plus} (a : Z.diagram.Occurrence i) (p : Z.Proper)
    (h : G.label i = some p) (x : I C) :
    Z.occurrenceMap a (Z.tests L x) = G.transfer p i h (Z.constant p x) := by
  cases a with
  | top e =>
    have h0 := (G.top_iff _).mpr ⟨e, rfl⟩
    exact absurd (h0.symm.trans h) (by simp)
  | levi e r =>
    exact (A.relevant e r p h).apply (ht e) (A.lowerTransfer p ⟨_, h⟩) x

include A ht in
theorem fixed {i : Z.diagram.Plus} (a : Z.diagram.Occurrence i) (x : I C) :
    Z.occurrenceMap a (Z.tests L x) ∈ Z.diagram.fixed i := by
  cases a with
  | top e => exact (A.top e).fixed (ht e) x
  | levi e r =>
    obtain ⟨p, h⟩ := Option.ne_none_iff_exists'.mp (G.proper e r)
    rw [A.levi ht (.levi e r) p h]
    exact (A.proper p ⟨_, h⟩).fixed (A.lowerTransfer p ⟨_, h⟩) (Z.constant p x)

include A ht in
/-- Comparison with the Levi filtration for the continuous reconstructed family. -/
theorem comparison (cov : Z.diagram.Covered) :
    G.Comparison (Z.tests L).toLinearMap (Z.extendedTests cov L).toLinearMap where
  top x := funext fun e => top_of_occurrence (G := G)
    (Classical.choice (Z.diagram.occurrence_nonempty cov _)) e rfl (Z.tests L x)
  levi x p i h := A.levi ht (Classical.choice (Z.diagram.occurrence_nonempty cov i)) p h x
  invariant x i := A.fixed ht (Classical.choice (Z.diagram.occurrence_nonempty cov i)) x
  relevant x e r := by
    obtain ⟨p, h⟩ := Option.ne_none_iff_exists'.mp (G.proper e r)
    exact (A.levi ht (.levi e r) p h x).trans
      (A.levi ht (Classical.choice (Z.diagram.occurrence_nonempty cov _)) p h x).symm
  irrelevant x e r := (A.irrelevant e r).apply (ht e) x

include A ht in
/-- The restricted elliptic tuple has a unique simultaneous extension in Haar lines. -/
theorem measured_extension (cov : Z.diagram.Covered) (x : MeasuredSource C) :
    ∃! u, Z.Extends u (Z.measuredTests L x) := by
  rw [← Z.projected_iff cov, Z.measured_coord]
  exact (A.comparison ht cov).range_le ⟨_, rfl⟩

include A ht in
/-- Cuspidal source tests have invariant stable cuspidal transfers, even without
the coverage assumption on the extended indices. -/
theorem measured_cusp : Z.measuredCuspidal.map (Z.measuredTests L) ≤ Z.measuredCuspidalTarget := by
  rintro _ ⟨x, hx, rfl⟩
  have h := (Z.mem_measuredCuspidal x).mp hx
  apply (Z.mem_measuredCuspidalTarget _).mpr
  intro e
  rw [Z.measuredTests_apply]
  refine ⟨⟨fun r => ?_, fun r => (A.irrelevant e r).apply (ht e) _⟩, (A.top e).fixed (ht e) _⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (G.proper e r)
  exact (A.levi ht (.levi e r) p hp _).trans
    ((congrArg (G.transfer p _ hp) (h p)).trans (map_zero _))

end ParabolicRows
end Langlands.Endoscopy.GeometricTransfer.KDiagram
