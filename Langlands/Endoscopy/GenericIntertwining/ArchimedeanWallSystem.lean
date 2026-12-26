import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootSpectrum
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallQuotients
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFace
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReturnIntegral

/-! # Integral systems from unnormalized line tests -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set
open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

/-- A direction lost between labels is represented by an actual inverted root. -/
theorem WeylLift.CompactLabel.inversions_nonempty {i j : CompactLabel S}
    {α : Module.Dual ℝ S.splitPart} (ha : α ∈ (labeling S).pos i)
    (hb : α ∉ (labeling S).pos j) : (i.lift.ratio j.lift).inversions.Nonempty := by
  obtain ⟨β, hβ, rfl⟩ := ((labeling S).chamber i).subset ha
  refine ⟨i.lift.split.dualMap β, ⟨i.lift.inverseLift.isRoot_split hβ,
    (i.lift.mem_positiveDirections hβ).mp ha⟩, ?_⟩
  change β (i.lift.split (i.lift.split.symm (j.lift.split j.pair.regularElement))) < 0
  rw [i.lift.split.apply_symm_apply]
  exact (j.pair.isRoot_apply_regularElement_ne_zero (j.lift.inverseLift.isRoot_split hβ)).lt_or_gt.resolve_right
    (fun hp => hb ((j.lift.mem_positiveDirections hβ).mpr hp))

namespace RootSpectrum

variable (D : RootSpectrum S) (B : RootBases S) (r : ℝ≥0)

/-- Geometric compatibility of the scalar arguments with the rays. The scale
and sign depend on the choice of the graded presentation. -/
def TraceAxes : Prop :=
  ∀ α ∈ S.rootDirections.roots, ∃ c : ℝ, c ≠ 0 ∧ S.IsTraceDual (c • α) (D.axis α)

theorem traceAxis (ht : D.TraceAxes) (i j : CompactLabel S) {α : Module.Dual ℝ S.splitPart}
    (ha : α ∈ (labeling S).pos i)
    (he : (labeling S).pos j = RootArrangement.cross ((labeling S).pos i) α) :
    ∃ δ, i.pair.IsTraceDual δ (D.axisAt i α) ∧
      ∀ β ∈ (i.lift.ratio j.lift).inversions, β ∈ ℝ ∙ δ := by
  obtain ⟨c, hc, hd⟩ := ht α (((labeling S).chamber i).subset ha)
  refine ⟨i.lift.split.dualMap (c • α), i.lift.inverseLift.traceDual_split hd, ?_⟩
  rw [map_smul, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
  exact i.lift.inversions_of_cross j.lift he

/-- Only the identity-representative chamber pairs are tested. The two
unnormalized continuations use the same root bases and real scale. -/
def WallTests (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    let i := chamber X
    let j := chamber Y
    let w := i.lift.ratio j.lift
    Wall.HasLineTests w (i.lift.act σ) (B.rootVolume r j.lift w)
      (B.rootVolume r i.lift w.inverseLift) (D.blocks α) (D.axisAt i α)

private theorem pull_normalization (a : WeylLift S P) (b : WeylLift S Q) (w : WeylLift P Q)
    (w' : WeylLift Q P) (he : w.inverseLift = w')
    {π : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {hu : π.IsUnitary}
    {L : WallSpectrum} {H : P.splitPart}
    (h : Wall.HasNormalization w π (B.rootVolume r b w) (B.rootVolume r a w.inverseLift) L H hu) :
    let μ := B.rootVolume r a w'
    let _ := MeromorphicFamily.pullSpace he (borel w'.domain)
    Wall.HasNormalization w π (B.rootVolume r b w) (MeromorphicFamily.pullMeasure he μ) L H hu := by
  subst w'
  exact h

variable {r} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)

theorem reversible (i j : CompactLabel S) {α : Module.Dual ℝ S.splitPart}
    (ha : α ∈ (labeling S).pos i)
    (he : (labeling S).pos j = RootArrangement.cross ((labeling S).pos i) α)
    (h : Wall.HasNormalization (i.lift.ratio j.lift) (i.lift.act σ)
      (B.rootVolume r j.lift (i.lift.ratio j.lift))
      (B.rootVolume r i.lift (i.lift.ratio j.lift).inverseLift)
      (D.blocks α) (D.axisAt i α) (i.lift.act_unitary hu)) :
    (B.integral hr hi hu D.multiplier i j).Reversible (B.integral hr hi hu D.multiplier j i) := by
  have hn := D.axisAt_ne i (((labeling S).chamber i).subset ha)
  obtain ⟨hf,hb⟩ := D.scalar_cross i j ha he
  obtain ⟨A,C,h₁,h₂,U,V,hp⟩ := pull_normalization B r i.lift j.lift _ _
    (i.lift.ratio_inverse j.lift) h
  exact RatioIntegral.reversible_of_wall hn hp
    ⟨univ, isOpen_univ, univ_nonempty, fun t _ => (hf t).symm⟩
    ⟨univ, isOpen_univ, univ_nonempty, fun t _ => (hb t).symm⟩

/-- The gallery conditions for the graded root integral system follow from
unnormalized line tests and the direction of the spectral arguments. -/
theorem system_of_tests (hc : B.CartanPaired) (ht : D.TraceAxes) (tests : D.WallTests B r σ) :
    IntegralSystem (B.integral hr hi hu D.multiplier) := by
  apply D.integralSystem B hr hi hu
  rintro X Y ⟨α, ha, hw, he⟩
  let i := chamber X
  let j := chamber Y
  have hrep := chamber_ratio_rep X Y
  obtain ⟨δ, hd, hδ⟩ := D.traceAxis ht i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hlost : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  have hn := inversions_nonempty (i := i) (j := j) ha hlost
  obtain ⟨L,T,h,h',hT⟩ := Wall.exists_refinements hrep hd hn hδ
  apply D.reversible B hr hi hu i j ha he
  have hadm := i.pair.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _
    (i.lift.act_irreducible hi) (i.lift.act_unitary hu)
  exact B.normalize_of_tests r i.lift j.lift h h' hrep hr rfl rfl hc
    (i.lift.act_unitary hu) hadm (D.axisAt_ne i (((labeling S).chamber i).subset ha))
    hT hd hδ (tests X Y α ha hw he)

end RootSpectrum

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
