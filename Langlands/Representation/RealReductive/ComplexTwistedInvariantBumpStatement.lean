import Langlands.Representation.RealReductive.ComplexTwistedInvariantExtensionStatement

/-! # Localizing a smooth twisted class function -/

noncomputable section

namespace Langlands.RealReductive

open Filter Set Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped ContDiff Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)

variable (n) in
/-- A relatively open conjugacy-stable set of unitary matrices with regular square
admits nonnegative smooth twisted class tests localized to its twisted saturation. -/
def ComplexTwistedInvariantBumpStatement : Prop :=
  ∀ U : Set K, IsOpen U →
    (∀ k ∈ U, ClozelRealPlace.IsRegular (k.val * k.val)) →
    (∀ x k : K, k ∈ U → x⁻¹ * k * x ∈ U) →
    ∀ a ∈ U, ∃ C : Set G, IsCompact C ∧ C ⊆ Subtype.val '' U ∧
      ∃ b : G → ℂ,
        (∀ g h, IsTwistedConjugate ⊤ (κ).inverseUnits g h → b g = b h) ∧
        tsupport b ⊆ (⋃ k ∈ C, twistedClass ⊤ (κ).inverseUnits k) ∧
        (∀ g : G, ∃ F : A → ℂ, ContDiffAt ℝ ∞ F g.val ∧
          ∀ᶠ h : G in 𝓝 g, b h = F h.val) ∧
        (∀ k : K, (b k.val).im = 0 ∧ 0 ≤ (b k.val).re) ∧
        0 < (b a.val).re

end Langlands.RealReductive
