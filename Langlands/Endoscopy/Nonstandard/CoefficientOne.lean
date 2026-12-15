import Langlands.Endoscopy.Nonstandard.LatticeCoefficient

/-! # The nonstandard coefficient for the identity isogeny -/

namespace Langlands.Endoscopy.Nonstandard

/-- With identical actions and Levi root sets the two relative indices are both one. -/
theorem coefficientOne (D : BasedDatum) {Γ : Type*} [Group Γ] [Finite Γ]
    (ρ : CommonAction (Isogeny.refl D) Γ) (M : LeviPair ρ) :
    CoefficientOneStatement D ρ M := by
  intro hρ hM
  have diagonal (S : Set D.I) : ρ.index S S = 1 := by
    change relativeIndex (invariantCoroots D ρ.second S)
      ((invariantCoroots D ρ.first S).map (AddMonoidHom.id D.YQ)) = 1
    rw [AddSubgroup.map_id, hρ]
    simp [relativeIndex]
  rw [CommonAction.coefficient, hM, diagonal, diagonal, div_one]

end Langlands.Endoscopy.Nonstandard
