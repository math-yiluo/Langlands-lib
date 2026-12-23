import Langlands.Stabilization.Local.Weighted.DescentCoefficients
import Langlands.Stabilization.Local.Weighted.WeightedGerm

/-! # The Levi interval in the induction formula for germs -/

noncomputable section
open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe a b c u v

/-- The split components of the Levi spaces between two fixed endpoints,
ordered by inclusion of components. The infimum is the intersection. -/
structure GermLeviInterval (Λ : Type a) [SemilatticeInf Λ] (E : Type b)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H : Type c) [CommGroup H] where
  space : Λ → Submodule ℝ E
  injective : Function.Injective space
  inf : ∀ i j, space (i ⊓ j) = space i ⊓ space j
  center : Λ → Subgroup H
  mono : Monotone center

namespace GermLeviInterval

variable {Λ : Type a} [SemilatticeInf Λ] {E : Type b} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H : Type c} [CommGroup H]
  (D : GermLeviInterval Λ E H)

/-- Ordinary or stable coefficient, extended by zero outside the indicated interval. -/
def coeff (stable : Bool) (g r m l : Λ) : ℂ :=
  if g ≤ m ∧ g ≤ l ∧ m ≤ r ∧ l ≤ r then
    if stable then
      (descentE (D.space g) (D.space r) (D.space m) (D.space l)
        (D.center g) (D.center m) (D.center l) : ℂ)
    else (descentD (D.space g) (D.space r) (D.space m) (D.space l) : ℂ)
  else 0

variable [OrderTop Λ] [Fintype Λ]

/-- The expression `X` of MW II.2.11, evaluated at `γ`. The map `s p k` is
constant term from `p` to `k`, so its transpose is distribution induction. -/
def induced (stable : Bool) (T : Λ → Tests.{u,v})
    (s : ∀ p k, (T p).Q →ₗ[ℂ] (T k).Q) (g : ∀ l k, Dist (T k) →ₗ[ℂ] Dist (T l))
    (m p : Λ) (γ : Dist (T ⊤)) : Dist (T p) :=
  ∑ k, D.coeff stable p ⊤ m k • (s p k).dualMap (g k ⊤ γ)

end GermLeviInterval
end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.GermLeviInterval.coeff
#check Langlands.Stabilization.Local.Weighted.GermLeviInterval.induced
