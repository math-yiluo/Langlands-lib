import Langlands.Endoscopy.Cover.Descent
import Langlands.Endoscopy.Cover.FinitePushout
import Langlands.Endoscopy.EllipticSL2.Auxiliary
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The elliptic SL₂ double cover and comparison character in the descent construction -/

noncomputable section

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 Langlands.GroupTheory

/-- The two group extensions, their pullback and the characters in quadratic coordinates.
For continuous χ-data the coordinates also identify the quotient topology. -/
def SplitDescentStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)] (hl : LocalClasses d),
    ∃ (C : GroupExtension (rootsOfUnity 2 ℂ) (rootCover d) (Torus d))
      (P : GroupExtension Fˣ (Extension d)ˣ (Torus d))
      (e : Pullback C.rightHom P.rightHom ≃* auxiliaryPullback d),
      C.rightHom = rootProjection d ∧ (∀ a, liftSign hl (C.inl a) = a.val) ∧
      P.rightHom = hilbertMap d ∧ P.inl = scalarUnits d ∧
      (∀ p, (e p).val = p.val.swap) ∧
      antiGenuineSpace C (rootsOfUnity 2 ℂ).subtype = EllipticSL2.genuineSpace d ∧
      ∀ η : (Extension d)ˣ →* ℂˣ,
        let μ := (auxiliaryMu η⁻¹ hl).comp e.toMonoidHom
        IsComparingCharacter C P (rootsOfUnity 2 ℂ).subtype (lambdaOne η⁻¹) μ ∧
        antiGenuineSpace P (lambdaOne η⁻¹) = auxiliarySpace η⁻¹ ∧
        (∀ (f : EllipticSL2.genuineSpace d) (p : Pullback C.rightHom P.rightHom),
          (auxiliaryComparison η⁻¹ hl f).val p.val.2 = f.val p.val.1 * (μ p : ℂ)) ∧
        ∀ [TopologicalSpace (Extension d)ˣ] [IsTopologicalGroup (Extension d)ˣ]
          (χ : (Extension d)ˣ →* ℂˣ) (hχ : IsChi d χ), Continuous χ →
          (∃ s : rootCover d ≃ₜ Torus d × rootsOfUnity 2 ℂ,
            ∀ x, (s x).1 = C.rightHom x ∧ (s x).2.val = liftSign hl x) ∧
          (∃ θ : GenuineCharacter C.inl, ∀ x, θ.val x = rootChi hχ x) ∧
          (Continuous η → ∃ ν : GenuineCharacter (pullbackExtension C P.rightHom).inl,
            ∀ p, ν.val p = μ p)

end Langlands.Endoscopy.Cover.EndoscopicSL2
