import Langlands.Endoscopy.LocalDuality.Components
import Langlands.GaloisCohomology.Global.Localization

/-! # Locally trivial classes of a complex dual centre -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.LocalDuality Galois GaloisCohomology ProfiniteCohomology

variable {F M : Type} [Field F] [AddCommGroup M]
  (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)

/-- Complex points, written additively, with contragredient action. -/
def centreRep : Rep ℤ Gal(AlgebraicClosure F/F) :=
  Rep.of (ρ.linHom (Representation.trivial ℤ _ (Additive ℂˣ)))

/-- The kernel of the action on characters fixes every complex point. -/
theorem centreRep_smooth (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))) :
    IsSmoothRep (centreRep ρ) := by
  refine ⟨fun z => ⟨⟨ρ.ker, hρ⟩, fun g => ?_⟩⟩
  have h : ρ g.val⁻¹ = 1 := ρ.ker.inv_mem g.property
  exact congrArg (fun f => (z : M →ₗ[ℤ] Additive ℂˣ).comp f) h

variable [NumberField F] (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))

/-- Kernel of localization in continuous degree-one Galois cohomology. -/
def kerOne :=
  letI := centreRep_smooth ρ hρ
  absoluteSha (PlaceEmbeddings.standard F) (centreRep ρ) 1

/-- Relative Tamagawa factor of the dual centre with character module `M`. -/
def tauOne : ℚ :=
  (Nat.card (Components ρ) : ℚ) / Nat.card (kerOne ρ hρ)

end Langlands.Stabilization.Coefficient
