import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergRoot
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMixed

/-! # Split, complex and multipliable directions on the same real group -/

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

/-- A split real direction, a complex direction with basis dilated by `√2`,
or a multipliable direction with two exponential frames. -/
def Wall.MixedRootWithHeisenberg (w : WeylLift P Q) (B : RootBases S) (a : WeylLift S P)
    (b : WeylLift S Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (D : WallSpectrum) (H : P.splitPart) : Prop :=
  Nonempty (RealRootData w B a b σ D H) ∨
  Nonempty (ComplexRootData w (B.uniformDilate (NNReal.sqrt 2) (by positivity)) a b σ D H) ∨
  Nonempty (HeisenbergRootData w B a b σ D H)

theorem Wall.MixedRootWithHeisenberg.tests [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
    {α : Dual ℝ P.splitPart} (h : MixedRootWithHeisenberg w B a b σ D H)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hd : P.IsTraceDual α H)
    (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    HasLineTests w σ (B.rootVolume 1 b w) (B.rootVolume 1 a w.inverseLift) D H := by
  rcases h with h | h | h
  · obtain ⟨c⟩ := h
    exact c.tests hi hu hd hn hl
  · obtain ⟨c⟩ := h
    have ht := c.tests hi hu hd hn hl
    rwa [RootBases.rootVolume_dilate, RootBases.rootVolume_dilate] at ht
  · exact h.some.tests hi hu hd hn hl

namespace RootSpectrum

variable {E : RootSpectrum S} {τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

/-- Allow the rank-one model to vary from one chamber wall to the next. -/
def MixedRootsWithHeisenberg (E : RootSpectrum S) (B : RootBases S)
    (τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    let i := chamber X
    let j := chamber Y
    MixedRootWithHeisenberg (i.lift.ratio j.lift) B i.lift j.lift (i.lift.act τ)
      (E.blocks α) (E.axisAt i α)

theorem RealRoots.mixedWithHeisenberg (h : E.RealRoots B τ) : E.MixedRootsWithHeisenberg B τ :=
  fun X Y α ha hw he => Or.inl (h X Y α ha hw he)

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

theorem MixedRootsWithHeisenberg.wallTests (h : E.MixedRootsWithHeisenberg B τ) (ht : E.TraceAxes)
    (hi : τ.IsIrreducible) (hu : τ.IsUnitary) : E.WallTests B 1 τ := by
  intro X Y α ha hw he
  have c := h X Y α ha hw he
  let i := chamber X
  let j := chamber Y
  obtain ⟨δ, hd, hl⟩ := E.traceAxis ht i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hn : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  exact MixedRootWithHeisenberg.tests c (i.lift.act_isIrreducible hi) (i.lift.act_unitary hu) hd
    (inversions_nonempty (i := i) (j := j) ha hn) hl

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
