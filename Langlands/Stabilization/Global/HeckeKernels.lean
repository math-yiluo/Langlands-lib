import Langlands.Stabilization.Coefficient.Global
import Langlands.Stabilization.Coefficient.KerOne

/-! # Localization kernels for products of dual centres -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Global
open Coefficient Endoscopy.Data Endoscopy.Parameter

namespace HeckeCentre

variable {F M : Type} [Field F] [AddCommGroup M]
  (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)

/-- A factor of the identity on the character module through a module
whose action has cyclic image. Torsion characters are allowed. -/
structure Factor where
  N : Type
  [add : AddCommGroup N]
  [fg : Module.Finite ℤ N]
  σ : Representation ℤ Gal(AlgebraicClosure F/F) N
  smooth : IsOpen (σ.ker : Set Gal(AlgebraicClosure F/F))
  cyclic : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ σ.ker)
  project : M →ₗ[ℤ] N
  includeMap : N →ₗ[ℤ] M
  project_action : ∀ g m, project (ρ g m) = σ g (project m)
  include_action : ∀ g n, includeMap (σ g n) = ρ g (includeMap n)

attribute [instance] Factor.add Factor.fg

/-- Different factors can use different cyclic extensions. -/
def CyclicPieces : Prop :=
  ∃ n : ℕ, ∃ P : Fin n → Factor ρ, ∀ m : M, ∑ i, (P i).includeMap ((P i).project m) = m

end HeckeCentre

open HeckeCentre

/-- The cohomological factor in Arthur (3.2.4) for products with
factorwise cyclic action on the centres. -/
def HeckeKernelsStatement : Prop :=
  KerOneStatement →
  (∀ {F M : Type} [Field F] [NumberField F] [AddCommGroup M] [Module.Finite ℤ M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))),
    (IsCyclic (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) → CyclicPieces ρ) ∧
    (CyclicPieces ρ → Subsingleton (kerOne ρ hρ))) ∧
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : GlobalData F D), CyclicPieces A.G.ρ → CyclicPieces A.H.ρ →
    A.G.kernelOrder = 1 ∧ A.H.kernelOrder = 1 ∧ k A = 1 ∧
    arthurCoefficient A = (componentOrder (kappaG L) : ℚ)⁻¹ *
      (barredCentreOrder D : ℚ)⁻¹ * (Nat.card D.Out : ℚ)⁻¹

end Langlands.Stabilization.Global
