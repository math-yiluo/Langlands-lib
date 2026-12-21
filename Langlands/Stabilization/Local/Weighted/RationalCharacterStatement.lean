import Langlands.Stabilization.Local.Weighted.RationalCharacter

/-! # Germ identities for characters with rational coefficients -/

open Filter Topology Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm
universe u

namespace Langlands.Stabilization.Local.Weighted

/-- Near the identity, the rational character construction extends ordinary
evaluation and scaling the character multiplies its root base by a constant. -/
def RationalCharacterLaws : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I],
    let A := residueNormalizedAbsoluteValue F
    let l := 𝓝 (1 : Torus F I)
    (∀ χ : I → ℚ, Tendsto (rationalEval F χ) l (𝓝 1)) ∧
    (∀ χ ψ : I → ℚ, ∀ᶠ t in l,
      rationalEval F (χ + ψ) t = rationalEval F χ t * rationalEval F ψ t) ∧
    (∀ m : I → ℤ, ∀ᶠ t in l,
      rationalEval F (fun i => (m i : ℚ)) t = (eval m t : F)) ∧
    (∀ χ : I → ℚ, ∀ᶠ t in l, rationalBase F χ t = A (2 * logPairing F χ t)) ∧
    (∀ (χ : I → ℚ) (q : ℚ), ∀ᶠ t in l,
      rationalBase F (q • χ) t = A (q : F) * rationalBase F χ t)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RationalCharacterLaws
