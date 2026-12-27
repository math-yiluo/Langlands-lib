import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Specialization of centralizer correction factors under induction -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.Weighted

open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm

universe u v

/-- MW II.1.7(9)–(11). Project first through the centralizer Levi or first
through the source space. The two routes give the same induced factors locally
at a general parameter, simultaneously for all intermediate Levi spaces. -/
def CorrectionSpecializationLaws : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a b c : Submodule ℝ E), IsRootSet R → b ≤ a → b ≤ c →
    ∀ (T : Finset E) (ρ τ : E → E),
    (∀ β ∈ T, ∃ r : ℝ, ρ β = r • β) →
    (∀ β ∈ T, restrictedRoot a β ≠ 0 → restrictedRoot a β ∈ restrictedRoots a R) →
    (∀ β ∈ (restrictedRoots c T).erase 0, τ β.val = (projectedRho c T ρ β : E)) →
    let U := ((restrictedRoots c T).erase 0).image (fun v : c => (v : E))
    let r := projectedRho a T ρ
    let s := projectedRho b U τ
    (∀ α : b, α ≠ 0 → s α = projectedRho b T ρ α ∧
      s α = ∑ δ ∈ restrictedRoots a R with restrictedRoot b δ.val = α,
        restrictedRoot b (r δ).val) ∧
    ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] {I J : Type} [Fintype I] [Fintype J]
      (χ : a → I → ℤ) (ψ : b → J → ℤ) (z : Torus F I) (t : Torus F J),
    t ∈ offRootWalls R b F ψ →
    (∀ δ ∈ restrictedRoots a R, restrictedRoot b δ.val ≠ 0 →
      eval (χ δ) z = eval (ψ (restrictedRoot b δ.val)) t) →
    let f := fun x => correctionFamily a r (perturbationBase a F χ x)
    let g := correctionFamily b s (perturbationBase b F ψ t)
    ∀ᶠ x in 𝓝 z, ∀ L : Submodule ℝ E, L ≤ b →
      let V := R.filter fun β => restrictedRoot L β = 0
      (∀ Q ∈ parabolics V b, ∀ P ∈ parabolics V a, Q ⊆ P →
        ∀ ξ : StrongDual ℝ b, f x P (extendParam b a ξ) = g Q ξ) ∧
      familyZeroValue V b (inducedFamily V b a (f x)) = leviCorrection R b L g

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CorrectionSpecializationLaws
