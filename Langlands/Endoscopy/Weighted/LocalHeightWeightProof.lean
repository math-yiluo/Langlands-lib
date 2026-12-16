import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.Endoscopy.Weighted.WeightTransportProof

/-! # Local height comparison for Arthur's relative weight -/

namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry Plancherel

universe u v w z

/-- Replacing negative valuation by the logarithm of the normalized absolute value
scales each projected vertex by `log q` after transport to the new coordinates. -/
theorem localHeightWeight : LocalHeightWeightStatement.{u,v,w,z} := by
  intro F _ _ _ _ M l
  have hheight (m : GroupScheme.rationalPoints M) :
      (localHeight M m).toAdd = l • valuationHeight M m := by
    ext χ
    rw [localHeight_apply, rationalNormLogarithm_eq_intValuation]
    change -l * _ = l * -((rationalCharacterValuation M m).toAdd χ : ℝ)
    rw [neg_mul, mul_neg]
  constructor
  · intro m χ
    constructor
    · rw [← exp_localHeight, Real.log_exp]
    · rw [hheight]
      rfl
  · intro I _ V _ _ _ _ _ W _ _ _ _ _ μ _ ν _ e c hc hν π π' hπ m y y'
    have hvertex (i : I) : y' i = l • e (y i) := by
      dsimp only [y', y]
      rw [hheight, ← smul_neg, map_smul, hπ]
    refine ⟨hvertex, ?_⟩
    have hl : 0 < l := Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
    rw [funext hvertex]
    simpa only [zero_add] using weightTransport μ ν e c hc hν l hl 0 y

end Langlands.Endoscopy.Weighted
