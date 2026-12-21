import Langlands.Endoscopy.GenericIntertwining.ArchimedeanStages

/-! # Refinement of the Jacquet cell for smooth induction -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory Filter
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {Q : ParabolicPair P.zeroLevi} {U : Subgroup G} {V : Subgroup P.zeroLeviSubgroup}

/-- The outer long representative conjugates the inner radical into the
ambient Jacquet cell, matching the two generic characters there. -/
structure CellProduct (a : JacquetCell V) (c d : JacquetCell U) (ψ : V →* ℂˣ) (χ : U →* ℂˣ) where
  long : d.long = c.long * (a.long : G)
  inner : ∀ y : a.domain, c.long * ((y : P.zeroLeviSubgroup) : G) * c.long⁻¹ ∈ d.domain
  outer : c.domain ≤ d.domain
  character : ∀ y, χ (Subgroup.inclusion d.le ⟨_, inner y⟩) = ψ (Subgroup.inclusion a.le y)

namespace CellProduct

variable {a : JacquetCell V} {c d : JacquetCell U} {ψ : V →* ℂˣ} {χ : U →* ℂˣ}
    (p : CellProduct a c d ψ χ)

def chart (t : a.domain × c.domain) : d.domain :=
  (⟨_, p.inner t.1⟩ : d.domain) * Subgroup.inclusion p.outer t.2

theorem argument (y : a.domain) (n : c.domain) :
    (p.chart (y, n) : G)⁻¹ * d.long =
      n.val⁻¹ * c.long * (((y : P.zeroLeviSubgroup)⁻¹ * a.long : P.zeroLeviSubgroup) : G) := by
  change (c.long * ((y : P.zeroLeviSubgroup) : G) * c.long⁻¹ * (n : G))⁻¹ * d.long = _
  rw [p.long, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem character_chart (y : a.domain) (n : c.domain) :
    χ (Subgroup.inclusion d.le (p.chart (y, n))) =
      ψ (Subgroup.inclusion a.le y) * χ (Subgroup.inclusion c.le n) := by
  rw [chart, map_mul, map_mul, p.character]
  rfl

variable [SFinite a.μ] [SFinite c.μ] {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
    {ν : Q.ComplexDual} {ω : Module.Dual ℂ σ.Space}
    {Λ : Module.Dual ℂ (Q.normalizedInductionSmooth σ ν)}

/-- Fubini for a family of sections with a prescribed restriction at every level.
It applies both to `levelSection` and to `WeylLift.targetLevel`. -/
theorem outerJacquet (hm : MeasurePreserving p.chart (a.μ.prod c.μ) d.μ)
    {X : Type*} (value : X → G → σ.Space) (level : G → X → Q.normalizedInductionSmooth σ ν)
    (hl : ∀ g F m, (level g F).val m = value F (g * (m : G))) {Ω : X → ℂ}
    (hi : ∀ f : Q.normalizedInductionSmooth σ ν,
      (∫ y, integrand a ψ ω f y ∂a.μ) = Λ f)
    (hd : ∀ F, let k := fun n : d.domain => ω (value F (n.val⁻¹ * d.long)) *
        (χ (Subgroup.inclusion d.le n) : ℂ)⁻¹
      Integrable k d.μ ∧ (∫ n, k n ∂d.μ) = Ω F) :
    OuterJacquet c χ level Λ Ω := by
  intro F
  let k := fun n : d.domain => ω (value F (n.val⁻¹ * d.long)) *
    (χ (Subgroup.inclusion d.le n) : ℂ)⁻¹
  have hk : Integrable k d.μ := (hd F).1
  have hk' : Integrable (fun t => k (p.chart t)) (a.μ.prod c.μ) :=
    hm.integrable_comp_of_integrable hk
  have he : (fun n : c.domain => Λ (level (n.val⁻¹ * c.long) F) *
      (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹) =
      fun n => ∫ y, k (p.chart (y, n)) ∂a.μ := by
    funext n
    rw [← hi, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [integrand, k]
    rw [hl, p.argument, p.character_chart, Units.val_mul, mul_inv, mul_assoc]
  dsimp only
  rw [he]
  refine ⟨hk'.integral_prod_right, ?_⟩
  have ha := hk.aestronglyMeasurable
  rw [← hm.map_eq] at ha
  rw [← integral_prod_symm (fun t => k (p.chart t)) hk', ← integral_map hm.measurable.aemeasurable ha,
    hm.map_eq]
  exact (hd F).2

/-- The level factorization on the intersection of two convergence regions. -/
theorem outer_of_continues (hm : MeasurePreserving p.chart (a.μ.prod c.μ) d.μ)
    {v : ℂ → Q.ComplexDual} {e : ℂ → P.ComplexDual}
    {L : ∀ z, Whittaker.functionals V ψ (Ind Q σ (v z))}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q (v z) (e z)))}
    {D D' A A' : Set ℂ} (ha : Continues a ψ σ v ω L D A)
    (hd : Continues d χ (P.refinementCoefficient Q σ)
      (fun z => P.parabolicRefinementParameter Q (v z) (e z)) ω Ω D' A')
    {z : ℂ} (hz : z ∈ A ∩ A') :
    OuterJacquet c χ (fun g => ParabolicPair.levelSection σ (v z) (e z) g) (L z).val (Ω z).val :=
  p.outerJacquet hm (fun F : WeylLift.refinedSource σ (v z) (e z) => F.val)
    (fun g => ParabolicPair.levelSection σ (v z) (e z) g) (fun _ _ _ => rfl)
    (fun f => (ha.integral z hz.1 f).2) (hd.integral z hz.2)

end CellProduct
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
