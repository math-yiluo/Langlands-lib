import Langlands.Endoscopy.LocalDuality.EllipticTorusReduction

/-! # Proof of the reduction for elliptic maximal tori -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- An elliptic Weyl twist of the Galois root datum of the preimage torus, realized by another
choice, gives an elliptic choice. -/
theorem localEllipticTorusReduction : LocalEllipticTorusReductionStatement.{u} := by
  intro hRoot hReal hTwist F K _ _ _ _ _ _ _ G hG
  obtain ⟨a, ha⟩ := hReal F K G hG
  obtain ⟨hAff, ι, hι, P, hP, hred, hsep, ρ, hρo, hρ⟩ :=
    hRoot F K G hG.isConnectedReductive a
  obtain ⟨w, hwl, hwc, hfix⟩ := hTwist F K ι _ _ P hred hsep ρ hρo
  obtain ⟨b, e, he⟩ := ha ι P hP ρ hρ w hwl hwc hfix
  refine ⟨b, fun ν hν => ?_⟩
  have h0 : e.symm ν = 0 := by
    refine hfix _ fun σ => e.injective ?_
    rw [he, LinearEquiv.apply_symm_apply, hν σ⁻¹]
  simpa using congrArg e h0

end Langlands.Endoscopy.LocalDuality
