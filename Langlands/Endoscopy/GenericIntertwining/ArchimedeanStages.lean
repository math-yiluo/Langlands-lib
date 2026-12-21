import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReduction

/-! # Local coefficients and induction in stages on smooth sections -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi}

/-- The outer integral with its inner functional already evaluated on each level. -/
def OuterJacquet [MeasurableSpace G] {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    {X Y : Type*} (level : G → X → Y) (ω : Y → ℂ) (Ω : X → ℂ) : Prop :=
  ∀ F, let f := fun n : c.domain => ω (level (n.val⁻¹ * c.long) F) *
        (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹
       Integrable f c.μ ∧ (∫ n, f n ∂c.μ) = Ω F

namespace WeylLift

variable (w : WeylLift Q S) (σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup)
    (ν : Q.ComplexDual) (η : P.ComplexDual)

abbrev refinedSource := (P.refinement Q).normalizedInductionSmooth
  (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q ν η)

abbrev refinedTarget := (P.refinement S).normalizedInductionSmooth
  (w.ambient.act (P.refinementCoefficient Q σ)) (w.ambient.parameter (P.parabolicRefinementParameter Q ν η))

/-- Restriction of the ambient output to the translate of the outer zero Levi. -/
def targetLevel (g : G) (F : w.refinedTarget σ ν η) :
    S.normalizedInductionSmooth (w.act σ) (w.parameter ν) :=
  ParabolicPair.levelSection (w.act σ) (w.parameter ν) η g
    ⟨F.val, by
      rw [← w.ambient_parameter ν η]
      exact F.property⟩

theorem targetLevel_apply (g : G) (F : w.refinedTarget σ ν η) (m : P.zeroLeviSubgroup) :
    (w.targetLevel σ ν η g F).val m = F.val (g * (m : G)) := rfl

theorem kernel_quotientEquiv (g : G) (F : refinedSource σ ν η) (m : P.zeroLeviSubgroup)
    (x : w.domain) :
    w.ambient.kernel F (g * (m : G)) (w.quotientEquiv x) =
      w.kernel (ParabolicPair.levelSection σ ν η g F) m x := by
  induction x using Quotient.inductionOn with
  | _ y =>
    change F.val (g * (m : G) * ((y : P.zeroLeviSubgroup) : G)⁻¹ * (w.rep : G)) =
      F.val (g * ((m : G) * ((y : P.zeroLeviSubgroup) : G)⁻¹ * (w.rep : G)))
    simp only [mul_assoc]

variable {w σ ν η} [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]
    {μ : Measure w.domain} {ξ : Measure w.ambient.domain}
    {J : w.Operator σ ν} {T : w.ambient.Operator (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q ν η)}

/-- The ambient integral acts by the inner operator at every level. -/
theorem level_eq (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hJ : w.Realizes μ J) (hT : w.ambient.Realizes ξ T) (g : G) (F : refinedSource σ ν η) :
    w.targetLevel σ ν η g (T F) = J (ParabolicPair.levelSection σ ν η g F) := by
  apply Subtype.ext
  funext m
  have ha := (hT F (g * (m : G))).1.aestronglyMeasurable
  rw [← hm.map_eq] at ha
  rw [targetLevel_apply, ← (hT F _).2, ← hm.map_eq, integral_map hm.measurable.aemeasurable ha,
    ← (hJ _ m).2]
  simp_rw [w.kernel_quotientEquiv σ ν η g F m]
  rfl

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {c : JacquetCell U}
    {Ω : Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q ν η))}
    {Ω' : Whittaker.functionals U χ (Ind (P.refinement S) (w.ambient.act (P.refinementCoefficient Q σ))
      (w.ambient.parameter (P.parabolicRefinementParameter Q ν η)))}
    {ω : Module.Dual ℂ (Q.normalizedInductionSmooth σ ν)}
    {ω' : Module.Dual ℂ (S.normalizedInductionSmooth (w.act σ) (w.parameter ν))}

/-- The two outer integrals are on the same cell. The inner coefficient may
already have been continued to this parameter. -/
theorem coefficient_of_level (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hJ : w.Realizes μ J) (hT : w.ambient.Realizes ξ T)
    (h : OuterJacquet c χ (fun g => ParabolicPair.levelSection σ ν η g) ω Ω.val)
    (h' : OuterJacquet c χ (w.targetLevel σ ν η) ω' Ω'.val)
    {C : ℂ} (hC : ∀ f, C * ω' (J f) = ω f) (F : refinedSource σ ν η) :
    C * Ω'.val (T F) = Ω.val F := by
  rw [← (h' (T F)).2, ← (h F).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [level_eq hm hJ hT, ← mul_assoc, hC]

theorem reduction_of_level (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hJ : w.Realizes μ J) (hT : w.ambient.Realizes ξ T)
    (h : OuterJacquet c χ (fun g => ParabolicPair.levelSection σ ν η g) ω Ω.val)
    (h' : OuterJacquet c χ (w.targetLevel σ ν η) ω' Ω'.val)
    {ι : Type*} {C : ι → ℂ} (i : ι) (hC : ∀ f, C i * ω' (J f) = ω f) :
    Reduction χ C w.ambient (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q ν η) T Ω Ω' [i] :=
  .single i ξ hT (coefficient_of_level hm hJ hT h h' hC)

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
