import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback
import Langlands.Endoscopy.Weighted.LogGermRigidity

/-! # Clearing the rational map on split centres in VII.9.2 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Weighted

open Endoscopy.Weighted.LogGerm CharZeroLocalField

universe u

/-- A map from a common split torus on which each root becomes a
positive power of a root, with exponent a unit at the place. -/
def UnitPullback (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I J : Type} [Fintype J]
    (S : Finset (I → ℤ)) (R : Finset (J → ℤ)) (D : J → I → ℤ) : Prop :=
  Function.Injective (pullReal D) ∧
  ∀ α ∈ R, ∃ β ∈ S, ∃ n : ℕ, 0 < n ∧ ¬residueChar F ∣ n ∧ pullChar D α = n • β

/-- Both maps can be integral after clearing a common denominator.
Only comparison in general position on the common torus is needed. -/
def NonstandardLogarithmsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F], 5 < residueChar F →
    ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (S : Finset (I → ℤ))
      (R : Finset (J → ℤ)) (R' : Finset (K → ℤ)) (D : J → I → ℤ) (D' : K → I → ℤ),
      SmallRootCoordinates S → UnitPullback F S R D → UnitPullback F S R' D' →
      ∀ (f : Torus F J → ℂ) (g : Torus F K → ℂ) (x y c : ℂ),
        Expansion R coordinateRadius f x → Expansion R' coordinateRadius g y →
        GenericEq S (f ∘ torusMap D) (c • (g ∘ torusMap D')) → x = c * y

end Langlands.Stabilization.Descent.Nonstandard.Weighted
