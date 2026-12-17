import Langlands.Ngo.Support.FibrationGeometry
import Langlands.GroupScheme.AffineStabilizersProof
import Langlands.AlgebraicGeometry.SchemePureDimensionProof
import Langlands.AlgebraicGeometry.PureFiberTotalDimensionProof
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.OneStep.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-! # Base change and fibre dimensions for the geometric conditions -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped ENat

namespace Langlands.Ngo.Support

open GroupScheme Langlands.AlgebraicGeometry.SchemeFiberGeometry

variable {S T : Scheme.{u}} {P : CommGroupScheme S} {M : Over S}
    {a : SchemeAction P.toGrp M} {d : ℕ}

/-- A fibre of natural-number dimension cannot be empty. -/
theorem WeakAbelianFibrationGeometry.surjective
    (h : WeakAbelianFibrationGeometry P M a d) : Surjective M.hom := by
  refine ⟨fun s => ?_⟩
  have hn : Nonempty (M.hom.fiber s) := by
    rw [← not_isEmpty_iff, ← topologicalKrullDim_eq_bot_iff_isEmpty, h.2.1 s]
    simp
  exact ⟨_, (M.hom.fiberHomeo s hn.some).2⟩

/-- Under componentwise purity, nonempty fibres have dimension `d`. -/
theorem projectivePureFibrationGeometry_iff :
    ProjectivePureFibrationGeometry P M a d ↔
      WeakAbelianFibrationGeometry P M a d ∧ StacksIsProjective M.hom ∧
        HasPureDimensionFibers d M.hom := by
  constructor
  · rintro ⟨hp, hs, hf, hg, ha⟩
    refine ⟨⟨hp.isProper, fun s => ?_, hg, ha⟩, hp, hf⟩
    obtain ⟨x, hx⟩ := M.hom.surjective s
    have hy : Nonempty (M.hom.fiber s) := by rw [← hx]; exact ⟨M.hom.asFiber x⟩
    let Z : irreducibleComponents (M.hom.fiber s) :=
      ⟨_, irreducibleComponent_mem_irreducibleComponents hy.some⟩
    rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
    exact le_antisymm (iSup_le fun W => (hf s W.1 W.2).le)
      (le_iSup_of_le Z (hf s Z.1 Z.2).ge)
  · rintro ⟨h, hp, hf⟩
    exact ⟨hp, h.surjective, hf, h.2.2⟩

/-- The weak geometric hypotheses persist under arbitrary pullback. -/
theorem WeakAbelianFibrationGeometry.baseChange
    (h : WeakAbelianFibrationGeometry P M a d) (b : T ⟶ S) :
    WeakAbelianFibrationGeometry ((CommGroupScheme.baseChange b).obj P)
      ((Over.pullback b).obj M) (Lie.pullAction b a) d := by
  obtain ⟨hf, hd, hg, ha⟩ := h
  exact ⟨inferInstanceAs (IsProper (pullback.snd M.hom b)),
    fun t => (topologicalKrullDim_fiber_eq_of_isPullback
      (IsPullback.of_hasPullback M.hom b) t).trans (hd (b t)),
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd P.X.hom b)),
    ha.baseChange b⟩

/-- Projectivity and componentwise purity also persist under arbitrary pullback. -/
theorem ProjectivePureFibrationGeometry.baseChange
    (h : ProjectivePureFibrationGeometry P M a d) (b : T ⟶ S) :
    ProjectivePureFibrationGeometry ((CommGroupScheme.baseChange b).obj P)
      ((Over.pullback b).obj M) (Lie.pullAction b a) d := by
  obtain ⟨hw, hp, hf⟩ := projectivePureFibrationGeometry_iff.mp h
  have : IsProper M.hom := hw.1
  have sq := IsPullback.of_hasPullback M.hom b
  exact projectivePureFibrationGeometry_iff.mpr ⟨hw.baseChange b,
    StacksIsProjective.of_isPullback sq.flip hp,
    fun t => (hasPureDimension_locallyFiniteType_fiberBaseChange_iff sq t d).mpr (hf (b t))⟩

/-- Comparison, base change, and the total dimension formula for the projective pure case. -/
theorem fibrationGeometry : FibrationGeometryStatement.{u} := by
  intro S P M a d
  refine ⟨projectivePureFibrationGeometry_iff,
    fun _ b => ⟨fun h => h.baseChange b, fun h => h.baseChange b⟩, ?_⟩
  intro h k _ p hp hpc
  obtain ⟨hproj, hsurj, hpure, _⟩ := h
  have : IsProper M.hom := hproj.isProper
  exact pureFiberTotalDimension k M.left S p M.hom d hp hpc inferInstance inferInstance
    hsurj hpure

end Langlands.Ngo.Support
