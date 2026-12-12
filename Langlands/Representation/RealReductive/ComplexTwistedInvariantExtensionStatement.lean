import Langlands.Representation.RealReductive.TwistedWeylTorus

/-! # Smooth invariant extensions from the regular compact locus -/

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
/-- A smooth matrix function invariant under unitary conjugation on the compact locus
extends to a smooth twisted class function if its restriction is supported on a compact
set of unitary matrices with regular square. The extension has support in the saturation
of that compact set. -/
def ComplexTwistedInvariantExtensionStatement : Prop :=
  ∀ C : Set G, IsCompact C → C ⊆ K →
    (∀ k ∈ C, ClozelRealPlace.IsRegular (k * k)) →
    ∀ f : A → ℂ, ContDiff ℝ ∞ f →
      (∀ x ∈ K, ∀ k ∈ K, f (x⁻¹ * k * x : G).val = f k.val) →
      (∀ k ∈ K, k ∉ C → f k.val = 0) →
      ∃ b : G → ℂ,
        (∀ k ∈ K, b k = f k.val) ∧
        (∀ g h, IsTwistedConjugate ⊤ (κ).inverseUnits g h → b g = b h) ∧
        tsupport b ⊆ (⋃ k ∈ C, twistedClass ⊤ (κ).inverseUnits k) ∧
        ∀ g : G, ∃ F : A → ℂ, ContDiffAt ℝ ∞ F g.val ∧
          ∀ᶠ h : G in 𝓝 g, b h = F h.val

end Langlands.RealReductive
