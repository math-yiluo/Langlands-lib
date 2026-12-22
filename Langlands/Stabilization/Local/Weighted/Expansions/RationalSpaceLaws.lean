import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace
import Langlands.Endoscopy.Weighted.LogGermRigidity

/-! # The logarithmic spaces under a common change of coordinates -/

open Filter Topology Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Common numerator coordinates identify the class spaces and class sums.
The rational spaces inherit finite dimension, restriction and separation from constants. -/
def RationalSpaceLawsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (N : ℕ), 0 < N →
    ∃ e : Germ (atOne F I) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ,
      (∀ f, e (germ F I f) = germ F I (fun t => f (t ^ N))) ∧
      ∀ (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)),
        (rationalU F N S n J).map e.toLinearMap = U F S n J ∧
        (∀ b, germ F I (rationalClassSum F N S n J b) ∈ rationalU F N S n J ∧
          e (germ F I (rationalClassSum F N S n J b)) = germ F I (classSum F S n J b)) ∧
        FiniteDimensional ℂ (rationalU F N S n J) ∧
        (∀ K, K ≤ J → rationalU F N (rootsIn S J) n K = rationalU F N S n K) ∧
        rationalU F N S 0 ⊥ = Submodule.span ℂ ({1} : Set (Germ (atOne F I) ℂ)) ∧
        (0 ∉ S → 0 < n → J ∈ classes S n →
          ∀ d : Torus F I → ℝ, IsRadius d →
          (∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 1, d t ≤ C * coordinateRadius t) →
          ∀ f, germ F I f ∈ rationalU F N S n J →
          ∀ c : ℂ, Equivalent S d f (fun _ => c) → germ F I f = 0 ∧ c = 0)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RationalSpaceLawsStatement
