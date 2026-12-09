import Langlands.Representation.NormalizedIntertwining.GenericSegmentInputs

/-!
# Step 2 of MW §I.8 (ii) for square-integrable blocks: the range equality

In the data of `SquareIntegrableSegmentDiagramStatement`, at every point `t`
satisfying (a) and (c), the normalized operators `N(w, ρ, λ(t))` and `N(ww', π', λ'(t))`
have the same range in `I(wρ, wλ(t))`. MW pp. 634–638 prove this at `s = 0` under (*).
The two target spaces are equal only after unfolding the segment shapes, so the equality of
ranges is stated pointwise with `inducedEval`, as in the conclusion of
`SquareIntegrableSegmentDiagramStatement`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

set_option maxHeartbeats 2000000 in
/-- The range equality of step 2, at every point satisfying (a) and (c). -/
def SquareIntegrableSegmentRangeStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (m : ℕ) (n k : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier)),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation) →
    ∀ (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k)),
    (∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation)) →
    ∀ (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (t : Fin m → ℂ),
    let S := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S) w'⁻¹ (segmentParameter k t)
    let S₂ := permutedShape (permutedShape S w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S w'⁻¹) w' (lam' t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := permutedShape S w'⁻¹) (w * w') π') lam'
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -1 < (lam' t j₁ - lam' t j₂).re) →
    (∀ i j : Fin m, i < j → -1 < (t i - t j).re) →
    ∀ A₂ A₃, IsValueAt H₂ t A₂ → IsValueAt H₃ t A₃ →
      (∀ f, ∃ h, ∀ g, inducedEval (A₂ h) g = inducedEval (A₃ f) g) ∧
        (∀ h, ∃ f, ∀ g, inducedEval (A₂ h) g = inducedEval (A₃ f) g)

end Langlands.NormalizedIntertwining
