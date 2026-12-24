import Langlands.Global.SimilitudePlaneComparison
import Langlands.Global.HermitianPlanePair
import Langlands.Global.HermitianPlaneIndependence
import Langlands.Global.HermitianGramRescale
import Langlands.Global.SimilitudeCongruenceTransport

/-! # Invariance of unitary similitude covolumes under hermitian twists -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
namespace Langlands.Global
open WeilSiegel

/-- Trace-compatible Haar measures on a rational unitary similitude group
and its hermitian twist induce counting quotients of equal total mass. -/
theorem unitarySimilitudeInnerTwistCovolume : UnitarySimilitudeInnerTwistCovolumeStatement := by
  apply unitarySimilitudeInnerTwistCovolume_of_planeMass
  intro B _ _ _ _ D _ _ _ θ hθ n _ σ τ _ e c x y hc hx hy h h' a ht ha
  -- Rescale both Gram matrices before passing to dual coordinates.
  have hΛ := integralOrder_isStableOrder θ
  obtain ⟨N,hN,i,i',hint,hb,hb',hi,hi'⟩ := exists_integralDualScale hΛ.span c x y hx hy
  let k := divideGramEntry hN ∘ adjoinGramEntry c x
  let k' := divideGramEntry hN ∘ adjoinGramEntry c y
  have hr : (diagonalGramUnit (adjoinGramEntry c x) : Matrix (Option (Fin n)) (Option (Fin n)) D) *
      e (a:B) = diagonalGramUnit (adjoinGramEntry c y) := by
    rw [ha, ← mul_assoc, Units.mul_inv, one_mul]
  have hw' := isWeightedGramChart_dual e k (a:B) k' (diagonalGramUnit_divide_mul hN hr)
  have hw := isWeightedGramChart_dual e k (frameOne σ:B) k (by
    rw [show (frameOne σ:B) = 1 from rfl, _root_.map_one, mul_one])
  have g := dualGramChart_adjoint (matrixAdjoint_divide hN h)
  have g' := dualGramChart_adjoint (matrixAdjoint_divide hN h')
  -- The matching hypothesis lists the twisted line first.
  intro Γ hΓ m l η η' ρ ρ' hη hη' hρ hρ' hn hn' hm
  have he := IsWeightedGramChart.planeMass_eq (a := a) (a' := frameOne σ)
    (η := η') (η' := η) (ρ := ρ') (ρ' := ρ)
    ht (IsFrameAdjoint.one σ) g' g i' i (frameRealSkewBasis hΓ l)
    hw' hw (fun _ => rfl) hb' hb hθ (fun j => divideGramEntry_inv_fixed hN (hc j))
    hΛ hint hi' hi hΓ hn' hn hm
  -- Return to the original charts without changing either line measure.
  rw [IsFrameAdjoint.planeMass_eq_line, IsFrameAdjoint.planeMass_eq_line] at he ⊢
  exact he.symm

end Langlands.Global
