-- Adapted for Lean 4.35.0 from formal-arithmetic-geometry/weil-conjectures@87f502c3c4df317abcd36def111a6a5e41bb1cd3 (WeilConjectures.DeligneLaumon.AffineLine.Perverse).
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module
public import WeilConjectures.DeligneLaumon.AffineLine.Perverse

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000
@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]

/-- The shifted lower class `ᵖD^{≥n} = ᵖD^{≥0}[-n]` of the perverse t-structure on a smooth
curve: `𝓗ᵃK = 0` for `a < n - 1`, and `𝓗ⁿ⁻¹K` has no
nonzero subsheaf of finite support. -/
def IsCurvePerverseGE (n : ℤ) (K : WeilComplex k₀ l X) : Prop :=
  (∀ a : ℤ, a < n - 1 → IsZero ((homologySheaf a).obj K)) ∧
    ∀ (G : WeilSheaf k₀ l X) (i : G ⟶ (homologySheaf (n - 1)).obj K), Mono i →
      (WeilSheaf.support G).Finite → IsZero G

theorem isCurvePerverseLower_iff_isCurvePerverseGE_zero (K : WeilComplex k₀ l X) :
    K.IsCurvePerverseLower ↔ K.IsCurvePerverseGE 0 := by
  have h : ((0 : ℤ) - 1) = -1 := by norm_num
  unfold IsCurvePerverseLower IsCurvePerverseGE
  rw [h]

end WeilComplex
end AlgebraicGeometry
