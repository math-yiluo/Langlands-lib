import Langlands.Stabilization.Spectral.ProperRemainder
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoTransfer

/-! # The proper family for the ordinary and pinned rational general linear group of degree two -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u

/-- One measured pair of Borels works for the two automorphisms. The only
proper Levi image is represented by the rational diagonal subgroup. -/
def GLTwoFamilyStatement : Prop :=
  ∃ b : GLTwoBorels,
    let L := parabolicLeviRationalImage ℚ b.X.p b.X.l
    let Γ := rationalSubgroup ℚ GLTwo.G
    L ≠ Γ ∧ GLTwoTransfer.exchange ∉ L ∧
    (∀ d ∈ rationalNormalizer Γ L, d ∈ L ∨ d * GLTwoTransfer.exchange⁻¹ ∈ L) ∧
    ∀ {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
      (B : Datum b.D.hG A), B.ω = 1 → (B.θ = MulEquiv.refl _ ∨ B.θ = GLTwoTransfer.pinned) →
      ∃ R : ProperFamily b.D B Unit, (R.levi ()).MF = L ∧
        (R.levi ()).UP = parabolicUnipotentImage ℚ b.X.p b.X.iU

end Langlands.Stabilization.Spectral
