import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallLineTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCharacter

/-! # Change of measure on an unnormalized wall integral -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall
open _root_.MeasureTheory Filter
open scoped _root_.Topology

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  [MeasurableSpace w.domain] {μ : Measure w.domain}
  {D : WallSpectrum} {p : ℂ → P.ComplexDual}

namespace WeylLift.Continuation

variable (A : w.Continuation σ μ) {r : ℝ} (hr : 0 < r)

include hr in
theorem shiftedRegion_smul : w.shiftedRegion (ENNReal.ofReal r • μ) = w.shiftedRegion μ := by
  have he : {ν | Integrable (w.weight ν) (ENNReal.ofReal r • μ)} =
      {ν | Integrable (w.weight ν) μ} := by
    ext ν
    exact integrable_smul_measure (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  funext n
  rw [shiftedRegion, shiftedRegion, he]

/-- Scale the measure and every numerator, retaining the denominators and their domains. -/
def rescale : w.Continuation σ (ENNReal.ofReal r • μ) where
  isOpen := by rw [shiftedRegion_smul hr]; exact A.isOpen
  isConnected := by rw [shiftedRegion_smul hr]; exact A.isConnected
  increasing := by rw [shiftedRegion_smul hr]; exact A.increasing
  cover := by rw [shiftedRegion_smul hr]; exact A.cover
  den := A.den
  num n ν := (r : ℂ) • A.num n ν
  entire := A.entire
  nonzero := A.nonzero
  initial := A.initial
  agree n ν h := by
    rw [shiftedRegion_smul hr] at h
    rw [smul_comm, A.agree n ν h]
  realizes ν h F g := by
    rw [shiftedRegion_smul hr] at h
    obtain ⟨hi, hj⟩ := A.realizes ν h F g
    refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hr.le, hj, ← Complex.coe_smul]
    rfl
  continuous_num n ν h := by
    rw [shiftedRegion_smul hr] at h
    exact (A.continuous_num n ν h).smul _
  regular F y L n := by
    change DifferentiableOn ℂ (fun ν => w.hilbertTest F y L ν ((r : ℂ) • A.num n ν)) _
    simp only [shiftedRegion_smul hr, map_smul, smul_eq_mul]
    exact (A.regular F y L n).const_mul _

theorem rescale_domain : (A.rescale hr).domain = A.domain := by
  change {ν | ∃ n, ν ∈ w.shiftedRegion (ENNReal.ofReal r • μ) n ∧ A.den n ν ≠ 0} = _
  rw [shiftedRegion_smul hr]
  rfl

theorem rescale_value (ν : P.ComplexDual) : (A.rescale hr).value ν = (r : ℂ) • A.value ν := by
  by_cases h : ν ∈ A.domain
  · have h' : ν ∈ (A.rescale hr).domain := by rwa [rescale_domain]
    let i : ℕ := h'.choose
    have hi : ν ∈ w.shiftedRegion μ i := by
      rw [← shiftedRegion_smul hr]
      exact h'.choose_spec.1
    have hn : A.den i ν ≠ 0 := h'.choose_spec.2
    rw [(A.rescale hr).value_of_mem h']
    change (A.den i ν)⁻¹ • ((r : ℂ) • A.num i ν) = _
    rw [← A.clear _ h hi, smul_comm (r : ℂ), inv_smul_smul₀ hn]
  · have h' : ν ∉ (A.rescale hr).domain := by rwa [rescale_domain]
    rw [(A.rescale hr).value_zero h', A.value_zero h, smul_zero]

end WeylLift.Continuation

section Tests

variable {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))} {x : P.ComplexDual}

theorem Wall.ProductTests.changeCharacter (h : ProductTests D.standard x A B) :
    ProductTests D x (fun z => (D.volumeRatio : ℂ) • A z)
      (fun z => (D.volumeRatio : ℂ) • B z) := by
  intro F hF L
  obtain ⟨a, ha⟩ := h F hF L
  refine ⟨a, ha.mono ?_⟩
  intro z hz
  simp only [pictureCoefficient, Representation.IntertwiningMap.smul_comp,
    Representation.IntertwiningMap.comp_smul, inPicture_smul, map_smul, smul_eq_mul] at hz ⊢
  rw [hz, D.density_inv, sq, mul_assoc, mul_assoc]

end Tests

namespace WeylLift

variable [MeasurableSpace w.inverseLift.domain] {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}

theorem LineTests.changeCharacter (h : LineTests A B D.standard H p) :
    LineTests (A.rescale D.volumeRatio_pos) (B.rescale D.volumeRatio_pos) D H p := by
  refine ⟨⟨h.line.eval, h.line.forward, h.line.backward⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.source
    refine ⟨x, ?_⟩
    simp only [Continuation.rescale_value, returning_smul]
    exact hx.changeCharacter
  · obtain ⟨y, hy⟩ := h.target
    refine ⟨y, ?_⟩
    simp only [Continuation.rescale_value, returning_smul]
    exact hy.changeCharacter

end WeylLift

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
