import Langlands.Global.HermitianThetaGrowth

/-! # The Fourier generator for the Hermitian mass comparison -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)

local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)

/-- A measurable adelic test bounded in norm by the absolute value of a
real Schwartz function on a finite lattice box, and zero outside that box. -/
def IsFrameBoxDominated (Φ : Z → ℂ) : Prop :=
  Measurable Φ ∧ ∃ P : Submodule ℤ B, Submodule.IsLattice ℚ P ∧ ∃ φ : SchwartzMap X ℂ,
    ∀ p, ‖Φ p‖ ≤ ‖frameBoxTest P φ p‖

theorem isFrameBoxDominated_of_local {G : Type*} [TopologicalSpace G]
    (F : G → Z → ℂ) (hF : LocallyFrameBoxDominated F univ) (g : G) (hg : Measurable (F g)) :
    IsFrameBoxDominated (F g) := by
  obtain ⟨U, -, hu, P, hP, f, -, h⟩ := hF g (mem_univ _)
  exact ⟨hg, P, hP, f g, h g hu⟩

theorem isFrameBoxDominated_of_phase (Φ : Z → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : IsFrameBoxDominated (z • Φ)) : IsFrameBoxDominated Φ := by
  obtain ⟨hm, P, hP, φ, hφ⟩ := h
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  refine ⟨?_, P, hP, φ, fun p => ?_⟩
  · simpa only [inv_smul_smul₀ hz0] using hm.const_smul z⁻¹
  · simpa only [Pi.smul_apply, norm_smul, hz, one_mul] using hφ p

variable [∀ i, SFinite (ν i)]

theorem integrable_adelicFrameMeasure_of_box
    (hg : ∀ P : Submodule ℤ B, Submodule.IsLattice ℚ P →
      (frameMeasureSum σ a dx dw dy P ν m).HasTemperateGrowth)
    (Φ : Z → ℂ) (hΦ : IsFrameBoxDominated Φ) :
    Integrable Φ (adelicFrameMeasure σ a dx dw dy ν m) := by
  obtain ⟨hm, P, hP, φ, hφ⟩ := hΦ
  have h := hg P hP
  have hi : Integrable φ (frameMeasureSum σ a dx dw dy P ν m) := φ.integrable
  rw [← map_restrict_adelicFrameMeasure] at hi
  have hbox : MeasurableSet (frameBox P) := by
    let : BorelSpace Bf := ⟨rfl⟩
    have hu := (RationalLattice.isCompact_isOpen_completedIntegralLattice P).2.measurableSet
    exact hu.prod (hu.prod hu)
  have hi' : Integrable (frameBoxTest P φ) (adelicFrameMeasure σ a dx dw dy ν m) :=
    (integrable_indicator_iff (measurable_snd hbox)).mpr
      (hi.comp_aemeasurable measurable_fst.aemeasurable)
  exact hi'.mono hm.aestronglyMeasurable (Filter.Eventually.of_forall hφ)

variable {Y I : Type*} [MeasurableSpace Y]

set_option maxHeartbeats 1400000 in
/-- Identify the weighted measure with the punctured theta measure and the
constant-weight integrals with the quadratic series without the point term.
Then the two Poisson identities imply Fourier invariance of the discrepancy. -/
theorem adelicFrameDiscrepancy_fourier
    (Γ : AddSubgroup Z) [Countable Γ] (η : Measure Y) [IsFiniteMeasure η]
    (T : Y → Z ≃ᵐ Z) (μ : Measure Z) (b : Z → Z → Circle) (q : I → Z → Circle)
    (hT : ∀ γ : Γ, Measurable fun y => T y γ)
    (hiso : ∀ᵐ y ∂η, MeasurePreserving (T y) μ μ ∧ ∀ x z, b (T y x) (T y z) = b x z)
    (h0 : ∀ᵐ y ∂η, T y 0 = 0)
    (he : puncturedThetaMeasure Γ η T = adelicFrameMeasure σ a dx dw dy ν m)
    (hg : ∀ P : Submodule ℤ B, Submodule.IsLattice ℚ P →
      (frameMeasureSum σ a dx dw dy P ν m).HasTemperateGrowth)
    (c : ℝ) (Φ : Z → ℂ) (hΦ : IsFrameBoxDominated Φ) (hF : IsFrameBoxDominated (phaseFourier μ b Φ))
    (hp : ∀ᵐ y ∂η, HasSum (fun γ : Γ => phaseFourier μ b (Φ ∘ T y) γ) (∑' γ : Γ, Φ (T y γ)))
    (hQ : quadraticPhaseSeries μ q (phaseFourier μ b Φ) = quadraticPhaseSeries μ q Φ)
    (h₁ : (∫ x, Φ x ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => c)) =
      η.real univ • phaseIntegralSeries μ q Φ)
    (h₂ : (∫ x, phaseFourier μ b Φ x ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => c)) =
      η.real univ • phaseIntegralSeries μ q (phaseFourier μ b Φ)) :
    adelicFrameDiscrepancy σ a dx dw dy ν m c (phaseFourier μ b Φ) =
      adelicFrameDiscrepancy σ a dx dw dy ν m c Φ := by
  let : BorelSpace Bf := ⟨rfl⟩
  let : IsModuleTopology Af Bf := ⟨rfl⟩
  let : T2Space Af := t2Space_finiteAdeles ℚ
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  let : T2Space Bf := T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  have hi := integrable_adelicFrameMeasure_of_box σ a dx dw dy ν m hg Φ hΦ
  have hi' := integrable_adelicFrameMeasure_of_box σ a dx dw dy ν m hg _ hF
  rw [← he] at hi hi'
  unfold adelicFrameDiscrepancy
  rw [h₁, h₂, ← he]
  exact integral_puncturedThetaMeasure_sub_series_fourier Γ η T hT μ b q Φ hiso h0 hp hi hi' hQ

end Langlands.Global.WeilSiegel
