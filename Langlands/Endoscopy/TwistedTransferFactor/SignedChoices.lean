import Langlands.Endoscopy.TwistedTransferFactor.ScaledCochain

/-! # Weil choices realizing a selection of Galois orbits -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor
universe u

open Classical in
/-- The chosen representative of each selected Galois orbit. -/
def RestrictedRoots.selectedReps {F : Type u} [Field F] (D : RestrictedRoots F)
    (P : D.Orbit → Prop) : Finset D.X :=
  Finset.univ.image (fun O : {O // P O} => D.rep O)

/-- For matching Weil and Galois orbits, every selection for the second factor
admits Langlands–Shelstad choices with that exact set of representatives. -/
def SignedChoicesStatement : Prop :=
  ∀ {F W : Type u} [Field F] [Group W] (D : RestrictedRoots F) (q : W →* (D.K ≃ₐ[F] D.K)),
    (∀ x ∈ D.R, ∀ σ, ∃ w, D.ρ (q w) x = D.ρ σ x) →
    ∀ P, D.Selects P → ∃ C : OrbitChoices D.X W,
      C.reps = D.selectedReps P ∧ C.v₀ = (fun _ => 1) ∧
      IsChiChoice q D.ρ D.R C.reps C.S C.v₀ C.v₁

end Langlands.Endoscopy.TwistedTransferFactor
