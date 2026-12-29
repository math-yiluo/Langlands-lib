import Langlands.Endoscopy.LocalDuality.ReductiveDuality

/-! # The local character and multiplicity of an inner twist -/

open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TwistedConjugacy
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The local invariant, in the direction from classes to characters of
components. Its order is the precise divisibility condition for the repeated
local factors to cancel on every fixed dual central element. -/
def TwistMultiplicityStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G),
    let h := hG.isConnectedReductive
    let ρ := fundamentalGroupGalois F G K h
    ∃ d : SchemeH1 F K G ≃ ReductiveClasses F K G h, IsReductiveClassMap F K G h d ∧
      ∃ χ : ReductiveClasses F K G h ≃* (Components ρ →* ℂˣ),
        (∀ (x : SchemeH1 F K G) (κ : fixedDual ρ),
          χ (d x) (component ρ κ) = torsionRestriction ρ κ (d x)) ∧
        ∀ x : SchemeH1 F K G,
          (x.val = neutral _ _ ↔ χ (d x) = 1) ∧
          0 < orderOf (d x) ∧
          ∀ n : ℕ, (∀ κ : fixedDual ρ, ∏ _ : Fin n, χ (d x) (component ρ κ) = 1) ↔
            orderOf (d x) ∣ n

end Langlands.Stabilization.Ordinary.Local
