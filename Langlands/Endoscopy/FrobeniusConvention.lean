import Langlands.Endoscopy.SpectralEuler
import Langlands.LocalFactor.InvariantsDual
import Langlands.LocalField.LocalFieldArithmetic

/-! # Arithmetic and geometric Euler factors on the local Weil group -/

noncomputable section
open Langlands.LocalFactor Langlands.Weil.Local
namespace Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (ρ : LocalWeilRepresentation.{u,v} F)

/-- The Euler factor of a finite dimensional Weil representation, with the
Frobenius lift explicit. -/
def frobeniusFactor (Φ : localWeilGroup F) : ReciprocalEntire :=
  spectralReciprocal ((FiniteRepresentation.invariants (localInertia F) ρ).representation Φ)
    F.canonicalTopologicalData.residueCardinality
    (by exact_mod_cast F.canonicalTopologicalData.residueCardinality_gt_one)

theorem frobeniusFactor_eq_of_degree {Φ Ψ : localWeilGroup F}
    (h : localDegree F Φ = localDegree F Ψ) :
    frobeniusFactor F ρ Φ = frobeniusFactor F ρ Ψ := by
  let r := (FiniteRepresentation.invariants (localInertia F) ρ).representation
  have hI : Φ * Ψ⁻¹ ∈ localInertia F := by
    change localDegree F (Φ * Ψ⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have ht : r (Φ * Ψ⁻¹) = 1 :=
    Representation.isTrivial_def (r.comp (localInertia F).subtype) ⟨_, hI⟩
  have hm := congrArg (fun f => f * r Ψ) ht
  have he : r Φ = r Ψ := by simpa only [← map_mul, inv_mul_cancel_right, one_mul] using hm
  unfold frobeniusFactor
  rw [show (FiniteRepresentation.invariants (localInertia F) ρ).representation Φ = _ from he]

/-- Deligne's geometric convention. -/
def deligneL : ReciprocalEntire := frobeniusFactor F ρ (localGeometricFrobenius F)

/-- Artin's arithmetic convention. -/
def artinL : ReciprocalEntire := frobeniusFactor F ρ (localGeometricFrobenius F)⁻¹

/-- Inverting Frobenius and taking the contragredient have the same effect on
inertia-fixed Euler determinants. -/
theorem frobeniusFactor_dual (hρ : ρ.IsContinuous) (Φ : localWeilGroup F) :
    frobeniusFactor F (FiniteRepresentation.dual ρ) Φ = frobeniusFactor F ρ Φ⁻¹ := by
  have hf := ((localWeilContinuity F ρ).2.2.2.2.mp
    ((localWeilContinuity F ρ).2.2.1.mp hρ)).1
  apply ReciprocalEntire.ext
  funext z
  simp only [frobeniusFactor, spectralReciprocal, spectralDenominator,
    eulerPolynomial_invariants_dual_eval _ ρ hf, eulerPolynomial_eval]

theorem deligneL_eq_artinL_dual (hρ : ρ.IsContinuous) :
    deligneL F ρ = artinL F (FiniteRepresentation.dual ρ) := by
  rw [artinL, frobeniusFactor_dual F ρ hρ, inv_inv]
  rfl

theorem artinL_eq_deligneL_dual (hρ : ρ.IsContinuous) :
    artinL F ρ = deligneL F (FiniteRepresentation.dual ρ) :=
  (frobeniusFactor_dual F ρ hρ _).symm

end Langlands.Endoscopy.LocalFactor
