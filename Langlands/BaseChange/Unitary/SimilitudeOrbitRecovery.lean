import Langlands.BaseChange.Unitary.SimilitudeOrbitPowerCoordinates
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitFamilies
import Langlands.BaseChange.Unitary.UnramifiedSimilitude
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-!
# Recovery of a fixed similitude orbit

Polynomial evaluation in the components of a conjugation-equivariant norm
recovers the translate of the multiplying factor in a family of orbits.
-/

open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory Set Topology
open Langlands.HarmonicAnalysis Langlands.Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

noncomputable section

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The matrix of a similitude in one component of the coefficient algebra. -/
def matrixComponent (w : C.unitary.W) : C.G →* Matrix (Fin n) (Fin n) (C.unitary.B w) :=
  (Pi.evalMonoidHom _ w).comp ((Units.coeHom _).comp C.matrixUnit)

@[fun_prop] theorem continuous_matrixComponent (w : C.unitary.W) : Continuous (C.matrixComponent w) :=
  (continuous_apply w).comp (Units.continuous_val.comp C.continuous_matrixUnit)

private theorem evaluateMatrixPowers_conjugate (w : C.unitary.W) {a y : C.G} (x : C.G)
    {v : Fin n → C.unitary.B w} (hv : IsUnit (cyclicBasisMatrix (C.matrixComponent w a) v))
    (hy : Commute y a) :
    evaluateMatrixPowers (cyclicMatrixCoordinates (C.matrixComponent w a) v (C.matrixComponent w y))
        (C.matrixComponent w (x⁻¹ * a * x)) = C.matrixComponent w (x⁻¹ * y * x) := by
  let M := C.matrixComponent w
  have h : SemiconjBy (M x) (M (x⁻¹ * a * x)) (M a) := by
    rw [SemiconjBy, ← map_mul, ← map_mul]
    congr 1
    group
  have he := (semiconjBy_evaluateMatrixPowers h (cyclicMatrixCoordinates (M a) v (M y))).eq
  rw [evaluateMatrixPowers_cyclicMatrixCoordinates hv (hy.map M)] at he
  change evaluateMatrixPowers (cyclicMatrixCoordinates (M a) v (M y)) (M (x⁻¹ * a * x)) = _
  calc
    _ = M (x⁻¹) * (M x * evaluateMatrixPowers (cyclicMatrixCoordinates (M a) v (M y))
        (M (x⁻¹ * a * x))) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = _ := by rw [he, ← mul_assoc, ← map_mul, ← map_mul]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- On a patch with specified cyclic vectors for the varying norm, the common
quotient of the family `s b * δ` has locally constant orbital integrals. -/
theorem integrable_locallyConstant_mul_orbit_of_cyclic [SigmaCompactSpace C.G]
    {B : Type*} [TopologicalSpace B] [T2Space B] (hB : HasCompactOpenNeighborhoodBasis B)
    (θ : C.G →* C.G) (hθ : Continuous θ) (δ : C.G)
    (hClosed : IsClosed (range fun x : C.G => twistedConj θ x δ))
    (N : C.G → C.G) (hN : Continuous N)
    (hNconj : ∀ x z, N (twistedConj θ x z) = x⁻¹ * N z * x)
    (s : B → C.G) (hs : Continuous s)
    (hH : ∀ b, twistedCentralizer θ δ ≤ twistedCentralizer θ (s b * δ))
    (hcomm : ∀ b, Commute (s b) (N (s b * δ)))
    (v : ∀ w : C.unitary.W, Fin n → C.unitary.B w)
    (hv : ∀ b w, IsUnit (cyclicBasisMatrix (C.matrixComponent w (N (s b * δ))) (v w)))
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    [OpensMeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) [IsFiniteMeasureOnCompacts ν]
    (f : SchwartzBruhat C.G) :
    (∀ b, twistedCentralizer θ (s b * δ) = twistedCentralizer θ δ) ∧
      (∀ b, Integrable (fun q => f (twistedOrbitFamily θ (fun b => s b * δ) hH (b, q))) ν) ∧
      IsLocallyConstant (fun b => ∫ q, f (twistedOrbitFamily θ (fun b => s b * δ) hH (b, q)) ∂ν) := by
  let H := twistedCentralizer θ δ
  let a := twistedOrbitFamily θ (fun b => s b * δ) hH
  let e (q : LeftQuotient H) :=
    Units.embedProduct C.unitary.R (C.matrixUnit (twistedOrbitFunction θ δ id q))
  have he := Units.isClosedEmbedding_embedProduct.comp (C.isClosedEmbedding_matrixUnit.comp
    (isClosedEmbedding_twistedOrbitFunction_id θ hθ δ hClosed))
  change IsClosedEmbedding e at he
  let : T2Space (LeftQuotient H) := he.isEmbedding.t2Space
  let evaluate (t : B → C.G) (p : B × C.G) (w : C.unitary.W) :=
    evaluateMatrixPowers (cyclicMatrixCoordinates (C.matrixComponent w (N (s p.1 * δ))) (v w)
      (C.matrixComponent w (t p.1))) (C.matrixComponent w (N p.2))
  have hEval (t : B → C.G) (ht : Continuous t) : Continuous (evaluate t) := by
    refine continuous_pi fun w => continuous_evaluateMatrixPowers ?_ ?_
    · exact (continuous_cyclicMatrixCoordinates (v w)
        ((C.continuous_matrixComponent w).comp (hN.comp (hs.mul continuous_const)))
        ((C.continuous_matrixComponent w).comp ht) (fun b => hv b w)).comp continuous_fst
    · exact (C.continuous_matrixComponent w).comp (hN.comp continuous_snd)
  let recover (p : B × C.G) : C.unitary.R × C.unitary.Rᵐᵒᵖ :=
    (evaluate (fun b => (s b)⁻¹) p * (C.matrixUnit p.2).val,
      MulOpposite.op ((C.matrixUnit p.2⁻¹).val * evaluate s p))
  have hrec : Continuous recover :=
    ((hEval _ hs.inv).mul (Units.continuous_val.comp (C.continuous_matrixUnit.comp continuous_snd))).prodMk
      (MulOpposite.continuous_op.comp
        ((Units.continuous_val.comp (C.continuous_matrixUnit.comp continuous_snd.inv)).mul (hEval _ hs)))
  have hEval_conj (t : B → C.G) (ht : ∀ b, Commute (t b) (N (s b * δ))) (b : B) (x : C.G) :
      evaluate t (b, twistedConj θ x (s b * δ)) = (C.matrixUnit (x⁻¹ * t b * x)).val := by
    funext w
    change evaluateMatrixPowers (cyclicMatrixCoordinates (C.matrixComponent w (N (s b * δ)))
      (v w) (C.matrixComponent w (t b))) (C.matrixComponent w (N (twistedConj θ x (s b * δ)))) = _
    rw [hNconj]
    exact C.evaluateMatrixPowers_conjugate w x (hv b w) (ht b)
  have hre : ∀ b q, recover (b, a (b, q)) = e q := by
    intro b q
    obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap H).surjective q
    change recover (b, twistedConj θ x (s b * δ)) =
      Units.embedProduct C.unitary.R (C.matrixUnit (twistedConj θ x δ))
    dsimp only [recover]
    rw [hEval_conj _ (fun b => (hcomm b).inv_left), hEval_conj s hcomm]
    have hx : (x⁻¹ * (s b)⁻¹ * x) * twistedConj θ x (s b * δ) = twistedConj θ x δ := by
      simp only [twistedConj_apply]
      group
    have hxInv : (twistedConj θ x (s b * δ))⁻¹ * (x⁻¹ * s b * x) = (twistedConj θ x δ)⁻¹ := by
      simp only [twistedConj_apply]
      group
    exact Prod.ext (congrArg (fun g : C.G => (C.matrixUnit g).val) hx)
      (congrArg (fun g : C.G => MulOpposite.op (C.matrixUnit g).val) hxInv)
  refine ⟨fun b => le_antisymm ?_ (hH b), ?_⟩
  · intro x hx
    have hxa : a (b, leftQuotientMap H x) = a (b, leftQuotientMap H 1) := by
      change twistedConj θ x (s b * δ) = twistedConj θ 1 (s b * δ)
      rw [twistedConj_one]
      exact hx
    have heq : e (leftQuotientMap H x) = e (leftQuotientMap H 1) := by
      rw [← hre b, ← hre b, hxa]
    have hxq := he.injective heq
    have hov := congrArg (twistedOrbitFunction θ δ id) hxq
    change twistedConj θ x δ = twistedConj θ 1 δ at hov
    rwa [twistedConj_one] at hov
  exact integrable_locallyConstant_of_orbit_recovery hB a
    (continuous_twistedOrbitFamily θ _ hH hθ (hs.mul continuous_const)) e he recover hrec hre ν f

end

end Langlands.BaseChange.Unitary.SimilitudeModel
