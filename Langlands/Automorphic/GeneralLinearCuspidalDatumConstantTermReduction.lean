import Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionStatement

/-! # The constant-term induction step from unfolding and detection

`GeneralLinearCuspidalDatumPacketUnfoldingStatement` and
`GeneralLinearCuspidalDatumUnfoldedDetectionStatement` imply
`GeneralLinearCuspidalDatumConstantTermStatement`: orthogonality to the packets of a cuspidal
datum makes the unfolded pairings vanish, and these detect the constant term. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- **The induction step from unfolding and detection.** The unfolding of the pseudo-Eisenstein
packets and the detection of the constant term by the unfolded pairings imply
`GeneralLinearCuspidalDatumConstantTermStatement`. -/
theorem generalLinearCuspidalDatumConstantTerm_of_unfolding
    (hU : GeneralLinearCuspidalDatumPacketUnfoldingStatement)
    (hD : GeneralLinearCuspidalDatumUnfoldedDetectionStatement) :
    GeneralLinearCuspidalDatumConstantTermStatement := by
  intro F _ _ _ r y k d hd hRefine hOrth P hP
  refine hD F r y k d hd hRefine P hP ?_
  intro S hS φ h₀ hφ hsmooth hsupp
  obtain ⟨f, v, c, hc, hf, hv, hunfold⟩ := hU F r k d hd S hS φ h₀ hφ hsmooth hsupp
  obtain ⟨hint, heq⟩ := hunfold P hP y
  refine ⟨hint, ?_⟩
  have hmem : v ∈ cuspidalDatumPacketSpace F r d hd S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h₀, f, hφ, hsmooth, hsupp, hf, hv⟩)
  have hzero := hOrth S hS v hmem
  rw [heq] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')

end Langlands.Automorphic.DiscreteHeckeIsolation
