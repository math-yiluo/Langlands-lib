import Langlands.Endoscopy.Real.StandardTransfer

/-! # The discrete standard real transfer scalar of AMR Appendix A -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.StandardClassical

open Langlands.Analysis.OperatorIdeals

universe u v w s i

/-- AMR (A.1), at a fixed realization of the two LLCs and geometric transfer. -/
def ProportionalityStatement {G : StandardClassical} {φ : DiscreteParameter G}
    {C : Correspondence.{w,s} G} {D : Geometry.{u,v} G}
    (P : Packet.{u,v,w,s,i} C φ D) (B : LinearSide C φ D) : Prop :=
  φ.TwistedDiscrete → ∃ z : ℂ, (forms P B).twisted = z • (forms P B).stable

/-- A stable test detected in the transfer image, as needed to identify the scalar. -/
def DetectionStatement {G : StandardClassical} {φ : DiscreteParameter G}
    {C : Correspondence.{w,s} G} {D : Geometry.{u,v} G}
    (P : Packet.{u,v,w,s,i} C φ D) (B : LinearSide C φ D) : Prop :=
  φ.TwistedDiscrete → (forms P B).HasNonzeroTest

/-- AMR Lemma A.1, with the orientation of (A.1). -/
def UnitNormStatement {G : StandardClassical} {φ : DiscreteParameter G}
    {C : Correspondence.{w,s} G} {D : Geometry.{u,v} G}
    (P : Packet.{u,v,w,s,i} C φ D) (B : LinearSide C φ D) : Prop :=
  φ.TwistedDiscrete → ∀ z : ℂ, (forms P B).twisted = z • (forms P B).stable → ‖z‖ = 1

/-- AMR Theorem A.5, including arbitrary discrete infinitesimal character. -/
def NormalizationStatement {G : StandardClassical} {φ : DiscreteParameter G}
    {C : Correspondence.{w,s} G} {D : Geometry.{u,v} G}
    (P : Packet.{u,v,w,s,i} C φ D) (B : LinearSide C φ D) : Prop :=
  φ.TwistedDiscrete → ∀ z : ℂ, (forms P B).twisted = z • (forms P B).stable → z = 1

variable {G : StandardClassical} {φ : DiscreteParameter G} {C : Correspondence.{w,s} G}
  {D : Geometry.{u,v} G} (P : Packet C φ D) (B : LinearSide C φ D)

/-- Uniqueness only needs one nonzero stable value after transfer. -/
theorem scalar_unique (hφ : φ.TwistedDiscrete) (hd : DetectionStatement P B)
    {z z' : ℂ} (hz : (forms P B).twisted = z • (forms P B).stable)
    (hz' : (forms P B).twisted = z' • (forms P B).stable) : z = z' := by
  obtain ⟨f, hf⟩ := hd hφ
  apply mul_right_cancel₀ hf
  exact DFunLike.congr_fun (hz.symm.trans hz') f

/-- Convert to the reciprocal convention of (A.2) for the same stable sum. -/
theorem reciprocal_scalar (hφ : φ.TwistedDiscrete) (hu : UnitNormStatement P B)
    {z : ℂ} (hz : (forms P B).twisted = z • (forms P B).stable) :
    z⁻¹ • (forms P B).twisted = (forms P B).stable := by
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hu hφ z hz]; exact one_ne_zero)
  rw [hz, inv_smul_smul₀ hne]

/-- Specialize a conditional comparison of local forms. Its independent inputs
must be realized for the actual pair. -/
theorem normalization_of_comparison (Inputs : LocalFormPair.{u} → Prop)
    (compareForms : ∀ (F : LocalFormPair.{u}) (z : ℂ),
      F.twisted = z • F.stable → ‖z‖ = 1 → Inputs F → z = 1)
    (realize : φ.TwistedDiscrete → Inputs (forms P B))
    (hu : UnitNormStatement P B) : NormalizationStatement P B := by
  intro hφ z hz
  exact compareForms (forms P B) z hz (hu hφ z hz) (realize hφ)

/-- Conditional comparison. Both the proportionality and normalization are inputs. -/
theorem forms_eq (hφ : φ.TwistedDiscrete) (ha : ProportionalityStatement P B)
    (hn : NormalizationStatement P B) : (forms P B).twisted = (forms P B).stable := by
  obtain ⟨z, hz⟩ := ha hφ
  rw [hz, hn hφ z hz, one_smul]

/-- On matching tests for Sp₂ the GL₃ trace equals a single packet sum,
conditional on the two local source statements. -/
theorem spTwo_transfer {ψ : DiscreteParameter spTwo} {E : Correspondence spTwo}
    {A : Geometry spTwo} (p : Packet E ψ A) (b : LinearSide E ψ A)
    (hψ : ψ.TwistedDiscrete) (ha : ProportionalityStatement p b) (hn : NormalizationStatement p b)
    (f : A.linear.Test) (t : A.classical.Test)
    (ht : A.classical.classOf t = A.transfer (A.linear.classOf f)) :
    spTwo.degree = 3 ∧ operatorTrace ((b.glRep.op f).comp b.T) = p.single t := by
  refine ⟨rfl, ?_⟩
  calc
    operatorTrace ((b.glRep.op f).comp b.T) = (forms p b).twisted f := rfl
    _ = (forms p b).stable f := DFunLike.congr_fun (forms_eq p b hψ ha hn) f
    _ = p.single t := p.transfer_fixed (DiscreteParameter.fixed_bc ψ) f t ht

end Langlands.Endoscopy.Real.StandardClassical
