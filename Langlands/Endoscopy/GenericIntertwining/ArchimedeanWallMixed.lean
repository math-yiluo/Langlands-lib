import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealRoot
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexRoot

/-! # Real and complex root homomorphisms on the same real group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup ArchimedeanFactors
open Wall WeylLift WeylLift.CompactLabel Module _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped NNReal

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}

namespace RootBases

/-- Multiply each root basis vector by the same positive real number. -/
def uniformDilate (B : RootBases S) (r : ℝ≥0) (hr : r ≠ 0) : RootBases S where
  basis α := (B.basis α).map (LinearEquiv.smulOfNeZero ℝ _ (r : ℝ) (by exact_mod_cast hr))

theorem uniformDilate_vector (B : RootBases S) (r : ℝ≥0) (hr : r ≠ 0) (i : Index S) :
    (B.uniformDilate r hr).vector i = (r : ℝ) • B.vector i := rfl

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

set_option maxHeartbeats 1000000 in
theorem rootVolume_dilate (B : RootBases S) (r : ℝ≥0) (hr : r ≠ 0)
    (b : WeylLift S Q) (w : WeylLift P Q) [MeasurableSpace w.domain] :
    (B.uniformDilate r hr).rootVolume r b w = B.rootVolume 1 b w := by
  have h : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  let f := (LinearEquiv.smulOfNeZero ℝ w.reverseSpace (r : ℝ) h).toContinuousLinearEquiv
  have hv : ((B.uniformDilate r hr).inversionBasis b w).addHaar = (B.inversionBasis b w).addHaar.map f := by
    rw [Basis.map_addHaar, eq_comm]
    apply addHaar_eq_of_subset
    intro i
    obtain ⟨j, hj⟩ := (B.mem_inversionBasis b w _).mp (Set.mem_range_self i)
    rw [Basis.map_apply, mem_inversionBasis]
    refine ⟨j, ?_⟩
    rw [uniformDilate_vector, map_smul, hj]
    rfl
  change ((B.uniformDilate r hr).inversionBasis b w).addHaar =
    (B.inversionBasis b w).addHaar.map ((r : ℝ) • ·) at hv
  rw [rootVolume, rootVolume, one_pow, one_smul, hv, map_addHaar_smul _ h,
    abs_of_nonneg (by positivity), ← NNReal.coe_pow, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
    Measure.coe_nnreal_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr), one_smul]

end RootBases

/-- A split real direction or a complex direction with the complex coordinate basis
obtained from the ambient real basis by dilation by `√2`. -/
def Wall.MixedRoot (w : WeylLift P Q) (B : RootBases S) (a : WeylLift S P)
    (b : WeylLift S Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (D : WallSpectrum) (H : P.splitPart) : Prop :=
  Nonempty (RealRootData w B a b σ D H) ∨
  Nonempty (ComplexRootData w (B.uniformDilate (NNReal.sqrt 2) (by positivity)) a b σ D H)

theorem Wall.MixedRoot.tests [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
    {α : Dual ℝ P.splitPart} (h : MixedRoot w B a b σ D H)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hd : P.IsTraceDual α H)
    (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    HasLineTests w σ (B.rootVolume 1 b w) (B.rootVolume 1 a w.inverseLift) D H := by
  rcases h with h | h
  · obtain ⟨c⟩ := h
    exact c.tests hi hu hd hn hl
  · obtain ⟨c⟩ := h
    have ht := c.tests hi hu hd hn hl
    rwa [RootBases.rootVolume_dilate, RootBases.rootVolume_dilate] at ht

namespace RootSpectrum

variable {E : RootSpectrum S} {τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

/-- Allow the kind of root homomorphism to vary from one chamber wall to the next. -/
def MixedRoots (E : RootSpectrum S) (B : RootBases S)
    (τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    let i := chamber X
    let j := chamber Y
    MixedRoot (i.lift.ratio j.lift) B i.lift j.lift (i.lift.act τ)
      (E.blocks α) (E.axisAt i α)

theorem RealRoots.mixed (h : E.RealRoots B τ) : E.MixedRoots B τ :=
  fun X Y α ha hw he => Or.inl (h X Y α ha hw he)

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

theorem MixedRoots.wallTests (h : E.MixedRoots B τ) (ht : E.TraceAxes)
    (hi : τ.IsIrreducible) (hu : τ.IsUnitary) : E.WallTests B 1 τ := by
  intro X Y α ha hw he
  have c := h X Y α ha hw he
  let i := chamber X
  let j := chamber Y
  obtain ⟨δ, hd, hl⟩ := E.traceAxis ht i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hn : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  exact MixedRoot.tests c (i.lift.act_isIrreducible hi) (i.lift.act_unitary hu) hd
    (inversions_nonempty (i := i) (j := j) ha hn) hl

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
