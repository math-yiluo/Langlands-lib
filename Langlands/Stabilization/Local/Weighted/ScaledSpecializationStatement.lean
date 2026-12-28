import Langlands.Stabilization.Local.Weighted.ScaledCorrectionStatement

/-! # Specialization of rational root factors near the smaller center -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.Weighted

open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm

universe u v z

/-- The two rational characters agree along the parameter maps after
multiplication by a common denominator. -/
def CharacterRestriction {F : Type u} [Field F] {I J : Type} [Fintype I] [Fintype J]
    {Z : Type z} (l : Filter Z) (j : Z → Torus F I) (t : Z → Torus F J)
    (χ : I → ℚ) (ψ : J → ℚ) : Prop :=
  ∃ (n : ℕ) (m₁ : I → ℤ) (m₂ : J → ℤ), 0 < n ∧
    (n : ℚ) • χ = (fun i => (m₁ i : ℚ)) ∧ (n : ℚ) • ψ = (fun i => (m₂ i : ℚ)) ∧
    ∀ᶠ z in l, eval m₁ (j z) = eval m₂ (t z)

/-- The scaled analogues of the coefficient specialization and family
restriction in II.1.7(9)–(11), with the torus maps tending to one. -/
def ScaledSpecializationLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I J : Type} [Fintype I] [Fintype J]
    {Z : Type z} (l : Filter Z) (j : Z → Torus F I) (t : Z → Torus F J),
    Tendsto j l (𝓝 1) → Tendsto t l (𝓝 1) →
    (∀ (χ : I → ℚ) (ψ : J → ℚ), CharacterRestriction l j t χ ψ →
      (∀ᶠ z in l, rationalBase F ψ (t z) ≠ 0) →
      ∀ᶠ z in l, ∀ᶠ x in 𝓝 (j z), rationalBase F χ x = rationalBase F ψ (t z)) ∧
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [Fintype Λ]
      (D : GermLeviInterval Λ E Unit) (R : Finset E) (m : Λ),
      let a := D.space ⊤
      let b := D.space m
      IsRootSet R → IsLeviSpace R a → (∀ k, IsLeviSpace R (D.space k)) →
      (∀ L ∈ leviSpaces R a, ∃ k, D.space k = L) →
      ∀ (T : Finset E) (ρ : E → E) (c : Submodule ℝ E) (τ : E → E),
      SupportedRays R a T → (∀ β ∈ T, ∃ s : ℝ, ρ β = s • β) → b ≤ c →
      (∀ α ∈ (restrictedRoots c T).erase 0, τ α.val = (projectedRho c T ρ α : E)) →
      let U := ((restrictedRoots c T).erase 0).image (fun α : c => (α : E))
      ∀ (χ : a → I → ℚ) (ψ : b → J → ℚ),
      (∀ β ∈ T, restrictedRoot b β ≠ 0 →
        CharacterRestriction l j t (χ (restrictedRoot a β)) (ψ (restrictedRoot b β))) →
      (∀ᶠ z in l, t z ∈ offRationalWalls b F U ψ) →
      let f := twistedCorrectionB a F T ρ χ
      let g := twistedCorrectionB b F U τ ψ
      ∀ᶠ z in l, ∀ᶠ x in 𝓝 (j z), ∀ r, r ≤ m →
        let V := R.filter fun β => restrictedRoot (D.space r) β = 0
        (∀ Q ∈ parabolics V b, ∀ P ∈ parabolics V a, Q ⊆ P →
          ∀ ξ : StrongDual ℝ b, f x P (extendParam b a ξ) = g (t z) Q ξ) ∧
        (∑ k, D.coeff false r ⊤ m k * leviCorrection R a (D.space k) (f x)) =
          leviCorrection R b (D.space r) (g (t z))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CharacterRestriction
#check Langlands.Stabilization.Local.Weighted.ScaledSpecializationLaws
