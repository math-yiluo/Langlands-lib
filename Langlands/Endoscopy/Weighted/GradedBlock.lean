import Langlands.Endoscopy.Weighted.GradedLaw
import Langlands.Endoscopy.Weighted.UnipotentBijection

/-! # Projection of radical Haar measure and commutators to a graded block -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe t u

/-- A retract of the radical with exponential coordinates and a graded
multiplication law. The fixed linear operator is used for the adjoint action. -/
structure GradedBlock (F : Type t) [Field F] [TopologicalSpace F]
    (U : Type u) [Group U] [TopologicalSpace U] (n : ℕ) where
  law : GradedLaw F n
  H : Subgroup U
  proj : U →ₜ* H
  retract : ∀ u : H, proj u.val = u
  E : (Fin n → F) ≃ₜ H
  neg : ∀ x, E (-x) = (E x)⁻¹
  mul : ∀ x y, E (law.mul x y) = E x * E y

namespace GradedBlock
variable {F : Type t} [Field F] [TopologicalSpace F]
  {U : Type u} [Group U] [TopologicalSpace U] {n : ℕ} (D : GradedBlock F U n)

def logProj (u : U) : Fin n → F := D.E.symm (D.proj u)

/-- The inverse adjoint action preserves the kernel and induces the fixed
operator followed by dilation on the quotient. -/
def Action (a : U ≃ₜ* U) (z : F) : Prop :=
  (∀ u, D.proj u = 1 → D.proj (a u) = 1) ∧
  ∀ x, D.proj (a (D.E x).val) = D.E (dilate D.law.w z (D.law.L.mulVec x))

end GradedBlock

/-- The projected logarithm carries Haar-null tests back to null tests.
The same coordinate computes the commutator and the inverse orbit of a
vector fixed by the kernel. -/
def GradedBlockStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F]
    {U : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {n : ℕ} (D : GradedBlock F U n) (du : Measure U) [du.IsHaarMeasure] [SigmaFinite du]
    (ν : Measure F) [ν.IsAddHaarMeasure],
    QuasiMeasurePreserving D.logProj du (Measure.pi fun _ => ν) ∧
    (∀ (a : U ≃ₜ* U) (z : F), D.Action a z →
      ∀ u, D.logProj (a u⁻¹ * u) = D.law.Δ (z-1) (D.logProj u)) ∧
    ∀ {κ : Type} [Fintype κ] (ρ : U →* Module.End F (κ → F)) (v : κ → F), v ≠ 0 →
      (∀ u, D.proj u = 1 → ρ u v = v) → ∀ (f : κ → MvPolynomial (Fin n) F),
      (∀ x, (fun j => MvPolynomial.eval x (f j)) = ρ (D.E x).val⁻¹ v) →
      (∃ j, MvPolynomial.eval 0 (f j) ≠ 0) ∧
      ∀ u, (fun j => MvPolynomial.eval (D.logProj u) (f j)) = ρ u⁻¹ v

end Langlands.Endoscopy.Weighted.Unramified.RankOne
