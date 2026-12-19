import Langlands.Endoscopy.GenericIntertwining.BlockWeylChart
import Langlands.Representation.NormalizedIntertwining.CocycleHaar

/-! # Length-additive products on GL Weyl quotients -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory

universe u v

section Composition

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E P : Parabolic G} {a : Lift D E} {b : Lift E P} {w : Lift D P}
  [ma : MeasurableSpace a.domain] [mb : MeasurableSpace b.domain] [mw : MeasurableSpace w.domain]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Composition for the specified measures and inducing representation, with
no correction of the underlying section values. -/
def LiftProduct.Composes (p : LiftProduct a b w) (ρ : Representation ℂ D.M V)
    (μ : Measure a.domain) (ν : Measure b.domain) (ξ : Measure w.domain) : Prop :=
  ∀ ⦃J₁ : (D.ind ρ).IntertwiningMap (E.ind (a.act ρ))⦄
    ⦃J₂ : (E.ind (a.act ρ)).IntertwiningMap (P.ind (b.act (a.act ρ)))⦄
    ⦃J : (D.ind ρ).IntertwiningMap (P.ind (w.act ρ))⦄,
    a.Realizes ρ μ J₁ → b.Realizes (a.act ρ) ν J₂ → w.Realizes ρ ξ J →
    J = (P.map (p.align ρ)).comp (J₂.comp J₁) ∧
      ∀ (f : D.sections ρ) (x : G),
        P.eval (w.act ρ) (J f) x = P.eval (b.act (a.act ρ)) (J₂ (J₁ f)) x

theorem LiftProduct.composes_of_one (p : LiftProduct a b w) (ρ : Representation ℂ D.M V)
    {μ : Measure a.domain} {ν : Measure b.domain} {ξ : Measure w.domain}
    [SFinite μ] [SFinite ν] (hM : IsClosed (D.M : Set G)) (hρ : IsSmooth ρ) (hz : p.z = 1)
    (d : WeylProductCoordinates a b) (hd : MeasurePreserving (d.chart w) (μ.prod ν) ξ) :
    p.Composes ρ μ ν ξ := by
  intro J₁ J₂ J h₁ h₂ h₃
  have e := p.eq_comp ρ d hM hρ hd h₁ h₂ h₃
  refine ⟨e, fun f x => ?_⟩
  rw [e]
  exact p.map_align_eval ρ hz (J₂ (J₁ f)) x

end Composition

namespace BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance blockMul_fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance blockMul_fieldValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance blockMul_fieldLocal : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance blockMul_fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance blockMul_fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance blockMul_glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance blockMul_glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

open MeasureTheory Plancherel.StandardIntertwining Geometric

local instance blockMul_secondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable (τ : Equiv.Perm (Fin B.length))
  (h : permutationInversionCount B.length (τ * σ) =
    permutationInversionCount B.length τ + permutationInversionCount B.length σ)

local notation "a₁" => weyl F B σ
local notation "a₂" => weyl F (permutedShape B σ) τ
local notation "a₃" => weyl F B (τ * σ)

/-- For a reduced product the signed lifts multiply with trivial discrepancy. -/
def weylMul : LiftProduct a₁ a₂ a₃ where
  z := 1
  central := (Subgroup.center _).one_mem
  rep := by
    rw [Subgroup.coe_one, mul_one]
    exact weylRepresentative_mul_of_length_additive (F := F) B h

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier)
  [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

include h in
/-- Use the inversion sections in both factors. Conjugated multiplication
preserves the precise Weyl measures, without a proportionality constant. -/
theorem exists_weylProductCoordinates :
    letI : MeasurableSpace (a₁).domain := borel _
    letI : MeasurableSpace (a₂).domain := borel _
    letI : MeasurableSpace (a₃).domain := borel _
    ∃ d : WeylProductCoordinates a₁ a₂,
      d.u = weylSection F B σ ∧ d.v = weylSection F (permutedShape B σ) τ ∧
      MeasurePreserving (α := (a₁).domain × (a₂).domain) (β := (a₃).domain) (d.chart a₃)
        ((weylMeasure F B σ μ).prod (weylMeasure F (permutedShape B σ) τ μ))
        (weylMeasure F B (τ * σ) μ) := by
  let _ : MeasurableSpace (a₁).domain := borel _
  let _ : MeasurableSpace (a₂).domain := borel _
  let _ : MeasurableSpace (a₃).domain := borel _
  have := sigmaFinite_weylMeasure F B σ μ
  have := sigmaFinite_weylMeasure F (permutedShape B σ) τ μ
  obtain ⟨c, hc, hrad⟩ := exists_inversionProduct (F := F) B h μ
  let r := Prod.map (weylChart F B σ).symm (weylChart F (permutedShape B σ) τ).symm
  let d : WeylProductCoordinates a₁ a₂ := {
    u := weylSection F B σ
    v := weylSection F (permutedShape B σ) τ
    section_u := weylSection_mk F B σ
    section_v := weylSection_mk F (permutedShape B σ) τ
    mem := by
      intro x y
      have hm := inversionRadical_mem (B := B) (τ * σ) (c (r (x, y)))
      rw [hrad] at hm
      exact hm }
  refine ⟨d, rfl, rfl, ?_⟩
  have he : d.chart a₃ = (weylChart F B (τ * σ)) ∘ c ∘ r := by
    funext t
    rw [Function.comp_apply, Function.comp_apply, weylChart_apply]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact (hrad (r t)).symm
  rw [he]
  exact (measurePreserving_weylChart F B (τ * σ) μ).comp (hc.comp
    ((measurePreserving_weylChart_symm F B σ μ).prod
      (measurePreserving_weylChart_symm F (permutedShape B σ) τ μ)))

/-- The two-step formula holds for every smooth inducing representation
on the common convergence domain of the three GL Weyl integrals. -/
theorem weyl_comp {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (standard F B).M V) (hρ : IsSmooth ρ) :
    letI : MeasurableSpace (a₁).domain := borel _
    letI : MeasurableSpace (a₂).domain := borel _
    letI : MeasurableSpace (a₃).domain := borel _
    (weylMul F B σ τ h).Composes
      (ma := borel (a₁).domain) (mb := borel (a₂).domain) (mw := borel (a₃).domain)
      ρ (weylMeasure F B σ μ) (weylMeasure F (permutedShape B σ) τ μ) (weylMeasure F B (τ * σ) μ) := by
  let _ : MeasurableSpace (a₁).domain := borel _
  let _ : MeasurableSpace (a₂).domain := borel _
  let _ : MeasurableSpace (a₃).domain := borel _
  have := sigmaFinite_weylMeasure F B σ μ
  have := sigmaFinite_weylMeasure F (permutedShape B σ) τ μ
  obtain ⟨d, _, _, hd⟩ := exists_weylProductCoordinates F B σ τ h μ
  exact (weylMul F B σ τ h).composes_of_one
      (ma := borel (a₁).domain) (mb := borel (a₂).domain) (mw := borel (a₃).domain)
      ρ (B.isClosed_leviSubgroup F.Carrier) hρ rfl d hd

end BlockModels
end Langlands.Endoscopy.GenericIntertwining
