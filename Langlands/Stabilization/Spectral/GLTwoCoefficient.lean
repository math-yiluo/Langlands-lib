import Langlands.Stabilization.Spectral.GLTwoFamily

/-! # The proper coefficient on a measured diagonal Levi -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

local notation "H" => AdelicGroupPoints ℚ GLTwo.G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ GLTwo.G
local notation "w" => GLTwoTransfer.exchange

/-- The two rational cosets on any presentation of the measured diagonal Levi,
with determinants computed on its actual height quotient. -/
def GLTwoCoefficientStatement : Prop :=
  LeviHeightActionStatement → ∀ (b : GLTwoBorels)
    {M : GroupScheme (Spec (CommRingCat.of ℚ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (X : InducingParabolic b.D M) (θ : H ≃* H),
    LeviHeight.IsGeometricTwist θ → (θ = MulEquiv.refl _ ∨ θ = GLTwoTransfer.pinned) →
    let L := leviDatum X θ
    L.MF = parabolicLeviRationalImage ℚ b.X.p b.X.l → L.MF ≠ Γ →
    (∀ d ∈ rationalNormalizer Γ L.MF, d ∈ L.MF ∨ d * (w)⁻¹ ∈ L.MF) →
    L.IsProper ∧ weylOrder Γ L.MF = 2 ∧ 1 ∈ twistedNormalizer Γ L.MF θ ∧ L.det 1 = 0 ∧
    ∃ hw : w ∈ twistedNormalizer Γ L.MF θ,
      let q : TwistedClass Γ L.MF θ := ⟦⟨w, hw⟩⟧
      L.classDet q = -2 ∧ (∀ r : RegularClass L, r.val = q) ∧ L.coefficient q = 1 / 4

end Langlands.Stabilization.Spectral
