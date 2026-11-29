import Langlands.BaseChange.TwistedUpperRadicalHaar

/-! # Two-block descent of twisted orbital integrals -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory ProductLeviChamber
open scoped NNReal

universe u v

set_option maxHeartbeats 800000 in
/-- Twisted orbital descent at regular exact norms in a two-block Levi. -/
theorem twoBlockTwistedOrbitalDescent : TwoBlockTwistedOrbitalDescentStatement.{u, v} := by
  intro F _ _ _ _ E _ _ _ _ _ σ l n hE
  let : FiniteDimensional F E := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  intro k hk hkn B
  let : MeasurableSpace (B.Levi E) := borel _
  let : BorelSpace (B.Levi E) := ⟨rfl⟩
  intro _ _ m d hm hblocks hC μG _ μH _ _ νG hνG e μHM νM hνM φ
  have hnorm := cyclicNorm_leviEmbedding_eq_of_blockwise B m d hblocks
  have hreg : IsRegularSemisimple (cyclicNorm σ l (B.leviEmbedding E d)) :=
    hnorm.symm ▸ hm.baseChange
  have hD := twistedRelativeParabolicDiscriminant_ne_zero_of_cyclicNorm B hE hnorm hm
  have hB : B.length ≤ 2 := le_rfl
  let c := (NNReal.sqrt (residueAbsoluteNNReal F
    (twistedRelativeParabolicDiscriminant B σ d)))⁻¹
  have hc : (c : ℝ) = twistedOrbitalDescentFactor σ B d := by
    simp only [c, twistedOrbitalDescentFactor, NNReal.coe_inv, Real.coe_sqrt]
    rfl
  rw [← hc]
  exact sigmaOrbitalIntegral_eq_constantTerm_of_radicalPushforward σ B hE d hreg hC
    μG μH νG hνG νM hνM c
    (fun a => map_twistedRadicalFibre_of_twistedConj σ B hE hB a d hD) φ

end Langlands.BaseChange
