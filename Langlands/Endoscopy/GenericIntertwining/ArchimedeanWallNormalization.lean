import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallReturnFamily
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeight
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFamily

/-! # Normalization of a pair of opposite continuations from the unnormalized product -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter Function
open scoped _root_.Topology Pointwise

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {D : WallSpectrum} {hσ : σ.IsUnitary} {hf : w.HeightAlong H}
  {hb : w.inverseLift.HeightAlong (w.split.symm H)}
  {U : ∀ ν, w.Operator σ ν} {V : ∀ t, w.inverseLift.Operator (w.act σ) t}

/-- The two regularizations live on their own parameter spaces. Inverse
identities use the canonical identification of the twice transported target. -/
structure NormalizedPair (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (D : WallSpectrum) (hσ : σ.IsUnitary) (hf : w.HeightAlong H)
    (hb : w.inverseLift.HeightAlong (w.split.symm H))
    (U : ∀ ν, w.Operator σ ν) (V : ∀ t, w.inverseLift.Operator (w.act σ) t) : Prop where
  forward : Regularizes (P.wallEval H) (fun ν => D.forward (ν H) • A.saturatedValue hσ hf ν) U
  backward : Regularizes (Q.wallEval (w.split.symm H)) (fun t => D.backward (t (w.split.symm H)) •
    B.saturatedValue (fun g => hσ (w.levi g)) hb t) V
  imaginary : ∀ ν : P.ComplexDual, (ν H).re = 0 →
    LeftInverse (w.returning (V (w.parameter ν))) (U ν) ∧
    RightInverse (w.returning (V (w.parameter ν))) (U ν)
  punctured : ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a, ∀ ν : P.ComplexDual, ν H = z →
    LeftInverse (w.returning (V (w.parameter ν))) (U ν) ∧
    RightInverse (w.returning (V (w.parameter ν))) (U ν)

namespace NormalizedPair

variable (h : NormalizedPair A B D hσ hf hb U V) (hH : H ≠ 0)

def forwardFamily (x : P.ComplexDual) : w.MeromorphicFamily σ x :=
  A.normalizedFamily hH D.forward_meromorphic hσ hf h.forward x

def backwardFamily (y : Q.ComplexDual) : w.inverseLift.MeromorphicFamily (w.act σ) y :=
  B.normalizedFamily (H := w.split.symm H) (fun he => hH (w.split.symm.injective (he.trans (map_zero _).symm)))
    D.backward_meromorphic (fun g => hσ (w.levi g)) hb h.backward y

theorem forward_regular (x : P.ComplexDual) {ν : P.ComplexDual} (hν : (ν H).re = 0) :
    (h.forwardFamily hH x).RegularAt ν :=
  A.regularAt_normalizedFamily hH D.forward_meromorphic hσ hf h.forward x hν

theorem backward_regular (y : Q.ComplexDual) {t : Q.ComplexDual}
    (ht : (t (w.split.symm H)).re = 0) : (h.backwardFamily hH y).RegularAt t :=
  B.regularAt_normalizedFamily (H := w.split.symm H)
    (fun he => hH (w.split.symm.injective (he.trans (map_zero _).symm))) D.backward_meromorphic
    (fun g => hσ (w.levi g)) hb h.backward y ht

end NormalizedPair

namespace OppositeChart.Coordinates

variable {𝔹 : Type d} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹] {L : Type e} [Group L]
  [TopologicalSpace L] [IsTopologicalGroup L] {S : RealReductiveGroup 𝔹 L}
  {T : ParabolicPair S} {c : OppositeChart w H T}
  [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  {μ₀ : Measure T.nilradicalSubgroup} [IsHaarMeasure μ₀]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]
  (h : c.Coordinates μ₀ μ η) (hw : w.rep = 1) (hσ : σ.IsUnitary)
  (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η) (hH : H ≠ 0)
  {p : ℂ → P.ComplexDual} (hp : WeylLift.CommonLine A B H p)
  (hpr : ∀ a, Plancherel D (fun z => A.value (p z))
    (fun z => w.returning (B.value (w.parameter (p z)))) a)

include h hw hμ hη hH hp hpr

set_option maxHeartbeats 1000000 in
theorem normalize (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H)) :
    ∃ U V, NormalizedPair A B D hσ hf hb U V := by
  have hA := A.curveRegularity hσ hp.forward
  have hB := w.curveRegularity_returning B hσ hp.backward
  have ha := fun (a : ℂ) (ha : a.re = 0) => h.adjoint hw hp hσ hμ hη hf hb ha
  have hj := A.saturatedValue_along hσ hf hp.forward (P.wallEval H) id (fun ν => hp.eval (ν H))
  have hk := w.along_returning B hσ hp.backward hb hp.eval
  obtain ⟨U, W, hU, hW, hi, he⟩ := regularize_arthur hσ (fun g => hσ (w.levi g))
    hp.forward.1.continuous hp.backward.1.continuous (P.wallDirection H) (P.wallEval_direction hH)
    continuous_id w.parameterEquiv.continuous (fun a _ => hA.2.2 a) (fun a _ => hB.2.2 a)
    ha hpr hj hk
  obtain ⟨V, rfl⟩ := (w.returningFamily σ).surjective W
  exact ⟨U, V, hU, (w.regularizes_returning_scaled_iff H D.backward _ V).mp hW, hi, he⟩

theorem normalize_of_inversions {α : Module.Dual ℝ P.splitPart} (hd : P.IsTraceDual α H)
    (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    ∃ hf hb U V, NormalizedPair (H := H) A B D hσ hf hb U V := by
  have hf : w.HeightAlong H := w.height_mem_span_of_inversions
    (by rw [hw]; exact R.maximalCompact.one_mem) (h.opposite hw) hd hi
  have hb : w.inverseLift.HeightAlong (w.split.symm H) :=
    w.reverse_height_mem_span w.inverseLift rfl
      (by simp [WeylLift.inverseLift, hw]) (h.opposite_reverse hw) hd hi
  exact ⟨hf, hb, h.normalize hw hσ hμ hη hH hp hpr hf hb⟩

end OppositeChart.Coordinates

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
