import Langlands.Representation.RealReductive.TwistedWeylTorus
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Localized tests for a Hermitian twist -/

namespace Langlands.RealReductive

open Filter Set Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped ContDiff Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)

variable (n) in
/-- Smooth twisted class tests can be localized in the saturation of a relatively open,
compact-twisted-invariant subset of the regular unitary locus. -/
def ComplexHermitianTwistedBumpStatement : Prop :=
  ∀ (σ : AlgebraInvolution ℝ A) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : A, σ X () = J * star (X ()) * J) →
    ∀ U : Set K, IsOpen U →
      (∀ k ∈ U, ClozelRealPlace.IsRegular (σ.twistedNorm k.val)) →
      (∀ k l : K, IsTwistedConjugate K σ.inverseUnits k.val l.val → k ∈ U → l ∈ U) →
      ∀ a ∈ U, ∃ C : Set G, IsCompact C ∧ C ⊆ Subtype.val '' U ∧
        ∃ b : G → ℂ,
          (∀ g h, IsTwistedConjugate ⊤ σ.inverseUnits g h → b g = b h) ∧
          tsupport b ⊆ (⋃ k ∈ C, twistedClass ⊤ σ.inverseUnits k) ∧
          (∀ g : G, ∃ F : A → ℂ, ContDiffAt ℝ ∞ F g.val ∧
            ∀ᶠ h : G in 𝓝 g, b h = F h.val) ∧
          (∀ k : K, (b k.val).im = 0 ∧ 0 ≤ (b k.val).re) ∧
          0 < (b a.val).re

end Langlands.RealReductive
