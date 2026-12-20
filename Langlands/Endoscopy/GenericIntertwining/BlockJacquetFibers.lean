import Langlands.Endoscopy.GenericIntertwining.BlockCompactJacquet
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetSlice

/-! # Jacquet evaluation along the fibers of a product of radicals -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 640000

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory
open _root_.Topology

universe u v

section Fibers

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} {p : X × Y → Z}

/-- Product coordinates for Jacquet integration. Each inner radical must
embed as a closed subspace at every fixed value of the outer coordinate. -/
def JacquetFibers (p : X × Y → Z) (μ : Measure X) (ν : Measure Y) (ξ : Measure Z) : Prop :=
  MeasurePreserving p (μ.prod ν) ξ ∧ ∀ y, IsClosedEmbedding fun x => p (x, y)

variable {f : Z → ℂ} {b : Y → X → ℂ} {χ : Y → ℂˣ}

theorem JacquetFibers.compact (hp : JacquetFibers p μ ν ξ) (hf : HasCompactSupport f)
    (he : ∀ x y, f (p (x, y)) = b y x * (χ y : ℂ)) (y : Y) : HasCompactSupport (b y) := by
  apply (hf.comp_isClosedEmbedding (hp.2 y)).mono
  intro x hx
  change f (p (x, y)) ≠ 0
  rw [he]
  exact mul_ne_zero hx (χ y).ne_zero

theorem JacquetFibers.integrate [SFinite μ] [SFinite ν] (hp : JacquetFibers p μ ν ξ)
    (hf : Integrable f ξ) (he : ∀ x y, f (p (x, y)) = b y x * (χ y : ℂ))
    {a : Y → ℂ} (ha : ∀ y, (∫ x, b y x ∂μ) = a y) :
    Integrable (fun y => a y * (χ y : ℂ)) ν ∧
    (∫ y, a y * (χ y : ℂ) ∂ν) = ∫ z, f z ∂ξ := by
  have h := hp.1.integrable_comp_of_integrable hf
  have hfun : (fun y => a y * (χ y : ℂ)) = fun y => ∫ x, (f ∘ p) (x, y) ∂μ := by
    funext y
    simp only [Function.comp_apply, he, integral_mul_const, ha]
  rw [hfun]
  refine ⟨h.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ h, ← hp.1.map_eq]
  exact (integral_map hp.1.measurable.aemeasurable
    (hp.1.map_eq.symm ▸ hf.aestronglyMeasurable)).symm

end Fibers

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : MeasurableSpace F.Carrier := borel _
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

variable {N M : ℕ} {B : BlockShape N} {Q : BlockShape M}
  {ψ : UnitaryAdditiveCharacter F.Carrier}
  {μ : Measure F.Carrier} [μ.IsAddHaarMeasure]
  {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
  {ρ : Blocks.{u,max u v} F.canonicalTopologicalData Q}
  {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
  {η : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData Q ρ)}
  {Ω : Functionals.{u,v} (B := B) ψ π} {Γ : Functionals.{u,v} (B := Q) ψ ρ}
  {s : Fin B.length → ℂ} {z : Fin Q.length → ℂ}

local notation "C" => jacquetCell F B μ
local notation "D" => jacquetCell F Q μ
local notation "T₀" => F.canonicalTopologicalData

theorem jacquetCell_sigmaFinite (F : PadicField.{u} p) (B : BlockShape N)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] : SigmaFinite (jacquetCell F B μ).μ := by
  let : LocallyCompactSpace (jacquetCell F B μ).domain :=
    (B.reverse.isClosed_unipotentSubgroup F.Carrier).locallyCompactSpace
  let : SecondCountableTopology (jacquetCell F B μ).domain :=
    TopologicalSpace.Subtype.secondCountableTopology
      ((jacquetCell F B μ).domain : Set (GeneralLinear N F.Carrier))
  let : SigmaCompactSpace (jacquetCell F B μ).domain := inferInstance
  let : (jacquetCell F B μ).μ.IsHaarMeasure := (jacquetCell F B μ).haar
  let : IsFiniteMeasureOnCompacts (jacquetCell F B μ).μ := inferInstance
  infer_instance

/-- Integration in stages for an individual section at any parameter.
Only the full scalar restriction is assumed compactly supported. -/
theorem jacquetEval_of_fibers {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {e : (D).domain × Y → (C).domain} (hp : JacquetFibers e (D).μ ν (C).μ)
    (hΩ : JacquetFamily F B π ψ μ ω Ω) (hΓ : JacquetFamily F Q ρ ψ μ η Γ)
    (f : induced T₀ B π s) (r : Y → induced T₀ Q ρ z) (χ : Y → ℂˣ)
    (hf : HasCompactSupport (cellRestriction ψ μ ω f))
    (he : ∀ x y, cellRestriction ψ μ ω f (e (x, y)) = cellRestriction ψ μ η (r y) x * (χ y : ℂ)) :
    Integrable (fun y => jacquetEval.{u,v} (B := Q) (π := ρ) Γ z (r y) * (χ y : ℂ)) ν ∧
    (∫ y, jacquetEval.{u,v} (B := Q) (π := ρ) Γ z (r y) * (χ y : ℂ) ∂ν) =
      jacquetEval.{u,v} (B := B) (π := π) Ω s f := by
  have := jacquetCell_sigmaFinite F Q μ
  obtain ⟨hi, hv⟩ := hΩ.integral_of_compactSupport f hf
  have hr (y : Y) : (∫ x, cellRestriction ψ μ η (r y) x ∂(D).μ) =
      jacquetEval.{u,v} (B := Q) (π := ρ) Γ z (r y) :=
    (hΓ.integral_of_compactSupport (r y) (hp.compact hf he y)).2
  have h := hp.integrate hi he hr
  exact ⟨h.1, h.2.trans hv⟩

end Langlands.Endoscopy.GenericIntertwining.BlockLine
