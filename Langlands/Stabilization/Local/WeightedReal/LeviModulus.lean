import Langlands.TraceFormula.Local.ConstantTerm.Basic
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The normalized constant term in left coordinates on a real Levi space -/

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.Endoscopy
open Langlands.TraceFormula.Local.ConstantTerm

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

/-- Conversion of the normalized constant term to left coordinates,
including the base-point modulus and its triviality for twists with a
positive power acting by zero Levi conjugation on the radical. -/
def LeviModulusStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) [TopologicalSpace X]
    (Y : Type z) [TopologicalSpace Y] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (B : TwistedSpace G X) (C : TwistedSpace P.leviSubgroup Y) (L : LeviChart B C),
    (∀ z, L.i z = (z : G)) → ∀ e : L.U ≃ₜ* P.nilradicalSubgroup, (∀ n, (e n : G) = n) →
    letI := R.locallyCompactSpace
    ∀ y : Y, let δ := L.j y
    ((∃ (r : ℕ) (a : P.leviSubgroup), r ≠ 0 ∧ (a : G) ∈ P.zeroLeviSubgroup ∧
      ∀ n : L.U, ((L.adU y)^[r] n : G) = (a : G) * n * (a : G)⁻¹) → L.modulus y = 1) ∧
    ∀ z : P.leviSubgroup,
      (L.modulus (C.left z y) : ℝ) = (L.modulus y : ℝ) * Real.exp (2 * P.rho (P.splitCoord z)) ∧
      ∀ (dg : Measure G) (dm : Measure P.leviSubgroup) (ψ : G →* ℂˣ) (f : X → ℂ),
        L.constantTerm dg dm ψ f (C.left z y) =
          (Real.exp (P.rho (P.splitCoord z)) : ℂ) / (NNReal.sqrt (L.modulus y) : ℂ) *
            ∫ p : L.U × L.K, (ψ p.2 : ℂ) *
              f (B.left ((p.2 : G)⁻¹ * (z : G) * (p.1 : G) * B.ad δ p.2) δ)
              ∂L.radicalMeasure dg dm

end Langlands.Stabilization.Local.WeightedReal
