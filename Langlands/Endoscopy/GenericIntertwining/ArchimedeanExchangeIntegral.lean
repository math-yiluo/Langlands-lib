import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviExchange
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPairedIntegral

/-! Reconstructing the full coefficient in the exchanged case. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.Realized
open Langlands.RealReductive MeasureTheory
open scoped _root_.InnerProductSpace

universe u v w d
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {c : Component H G}
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (r : c.Realized S R) (P : ParabolicPair S)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (π : HilbertRepresentation.{w,d} (r.fullLevi P hp))
  {V : Submodule ℂ π.Space} (hV : (r.leviCharts P hp).Constituent π V)
  (ν : P.ComplexDual) (hex : V.map (π.action (r.leviCharts P hp).ε).toLinearMap = Vᗮ)
  (hν : (r.selfOuter P hp).parameter ν = ν) {ξ : P.ComplexDual}
  (hξ : SplitAction ((r.leviCharts P hp).part π hV) ξ)
local notation "D" => HilbertRepresentation.action π (Component.ε (leviCharts r P hp))
local notation "σ" => onZero (part (leviCharts r P hp) π hV)
local notation "J" => exchange r P hp π hV ν hex hν hξ

/-- Recombine projected values, correcting the reflected argument by `B`. -/
def exchangeValues (B : V →L[ℂ] V) : (G → V) →ₗ[ℂ] (G → π.Space) where
  toFun := c.pairValues V.subtypeL (((D).comp V.subtypeL).comp B)
  map_add' f f' := by
    funext g
    simp only [pairValues, Pi.add_apply, map_add]
    abel
  map_smul' z f := by
    funext g
    simp only [pairValues, Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]

include hV hex in
theorem exchangeValues_project (B : V →L[ℂ] V) (f : G → V) (g : G) :
    r.project P hp π hV (r.exchangeValues P hp π B f g) = f g := by
  change r.project P hp π hV (V.subtype (f g) + (D) (V.subtype (B (f (g * c.ε))))) = _
  erw [map_add, r.project_self P hp π hV, r.project_other P hp π hV hex, add_zero]

include hV hex in
theorem exchangeValues_injective (B : V →L[ℂ] V) :
    Function.Injective (r.exchangeValues P hp π B) := by
  intro f f' he
  funext g
  rw [← r.exchangeValues_project P hp π hV hex B f g, he,
    r.exchangeValues_project P hp π hV hex]

theorem exchangeValues_translate (B : V →L[ℂ] V) (f : G → V) (x g : G) :
    r.exchangeValues P hp π B (fun z => f (x⁻¹ * z)) g =
      r.exchangeValues P hp π B f (x⁻¹ * g) := by
  change V.subtype (f (x⁻¹ * g)) + (D) (V.subtype (B (f (x⁻¹ * (g * c.ε))))) =
    V.subtype (f (x⁻¹ * g)) + (D) (V.subtype (B (f (x⁻¹ * g * c.ε))))
  rw [mul_assoc]

include hex hν hξ

theorem exchange_input (F : r.fullSections P hp π ν) :
    c.pairValues V.subtypeL ((D).comp V.subtypeL) ((J) F).val = F.val := by
  exact congrArg Subtype.val ((J).symm_apply_apply F)

variable {Q : ParabolicPair S} {w : WeylLift P Q} (a : WeylReflection c w)
  [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}

theorem exchange_integral
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    {T : w.Operator σ (ν + ξ)} (hT : w.Realizes μ T) (hμ : μ.map a.changeVariables = μ)
    (F : r.fullSections P hp π ν) (g : G) :
    IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep)
      (μ.map (c.domainInc w)) F.val g
      (r.exchangeValues P hp π ((σ).action a.m⁻¹)
        (lift T (c.compatible_none none _) ((J) F)).val g) := by
  have h := a.paired_inc hT hμ V.subtypeL ((D).comp V.subtypeL) ((J) F) g
  rw [← r.exchange_input P hp π hV ν hex hν hξ F]
  exact h

theorem exchange_outer_integral (e : c.Outer P P)
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    {T : w.Operator (e.act σ) (e.parameter (ν + ξ))} (hT : w.Realizes μ T)
    (hμ : μ.map a.changeVariables = μ) (F : r.fullSections P hp π ν) (g : G) :
    IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε)
      (μ.map (domainOuter e w)) F.val g
      (r.exchangeValues P hp π ((e.act σ).action a.m⁻¹)
        (liftOuter e T (c.compatible_none none _) ((J) F)).val g) := by
  have h := a.paired_outer e hT hμ V.subtypeL ((D).comp V.subtypeL) ((J) F) g
  rw [← r.exchange_input P hp π hV ν hex hν hξ F]
  exact h

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.Realized
