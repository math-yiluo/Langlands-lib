import Langlands.Endoscopy.Generic.EvenOrbit
import Langlands.Endoscopy.Generic.UnitaryOrbit
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Invariant trace pairings and exponential charts for classical groups -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered.TraceCartan QuasiSplitUnitary

/-- Conjugation acts additively on the even orthogonal Lie algebra. -/
@[instance_reducible] def evenLinearAdjoint {F : Type} [Field F] (m : ℕ) (d : Fˣ) :
    DistribMulAction (evenPoints m d) (EvenOrthogonal.lieSpace m d) where
  toMulAction := evenAdjoint m d
  smul_zero g := by
    apply Subtype.ext
    exact (congrArg (· * (g.val⁻¹).val) (mul_zero g.val.val)).trans (zero_mul _)
  smul_add g x y := by
    apply Subtype.ext
    exact (congrArg (· * (g.val⁻¹).val) (mul_add g.val.val x.val y.val)).trans (add_mul _ _ _)

/-- Conjugation acts additively on the unitary Lie algebra. -/
@[instance_reducible] def unitaryLinearAdjoint {F : Type} [Field F] (a : Fˣ)
    [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    DistribMulAction (groupOf (UnitaryRegular.conjugation a) n) (UnitaryRegular.lieSpace a n) where
  toMulAction := unitaryAdjoint a n
  smul_zero g := by
    apply Subtype.ext
    exact (congrArg (· * (g.val⁻¹).val) (mul_zero g.val.val)).trans (zero_mul _)
  smul_add g x y := by
    apply Subtype.ext
    exact (congrArg (· * (g.val⁻¹).val) (mul_add g.val.val x.val y.val)).trans (add_mul _ _ _)

/-- The scaled trace pairings satisfy the Fourier hypotheses. Matrix exponential
charts exist and every such chart intertwines the action on its overlaps. -/
def AdjointChartStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (c : Fˣ),
    (∀ (m : ℕ) (d : Fˣ),
      let G := evenPoints m d
      let Y := EvenOrthogonal.lieSpace m d
      let β := (c : F) • EvenOrthogonal.lieTrace m d
      letI := evenLinearAdjoint m d
      β.IsSymm ∧ β.Nondegenerate ∧ (∀ (g : G) x y, β (g • x) (g • y) = β x y) ∧
      (∃ e : OpenPartialHomeomorph Y G, 0 ∈ e.source ∧ e 0 = 1 ∧
        ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) ∧
      ∀ e : OpenPartialHomeomorph Y G,
        (∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) →
        ∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) ∧
    (∀ (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
      letI := LocalField.FiniteExtension.normedField F (Extension a)
      let G := groupOf (UnitaryRegular.conjugation a) n
      let Y := UnitaryRegular.lieSpace a n
      let β := (c : F) • UnitaryRegular.lieTrace a n
      letI := unitaryLinearAdjoint a n
      β.IsSymm ∧ β.Nondegenerate ∧ (∀ (g : G) x y, β (g • x) (g • y) = β x y) ∧
      (∃ e : OpenPartialHomeomorph Y G, 0 ∈ e.source ∧ e 0 = 1 ∧
        ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) ∧
      ∀ e : OpenPartialHomeomorph Y G,
        (∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) →
        ∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹)

end Langlands.Endoscopy.Generic
