import Langlands.Representation.Category.UniverseLiftFinitenessProof
import Langlands.Representation.Classification.LeftCuspidalDerivative.PieceStructure
import Langlands.Representation.Derivative.BinaryTensorInducedQuotient
import Langlands.Representation.Induction.BinaryProductTensor
import Langlands.Representation.Induction.BinaryTwoBlockIso
import Langlands.Representation.Induction.Equivalences

/-! # The binary Levi input in the rational carrier universe -/

noncomputable section
namespace Langlands.Aubert.ActualCutComplex
open GeneralLinear Derivative SmoothRep Induction.BinaryTensor
universe u v w
set_option maxHeartbeats 600000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)

/-- Changing the inducing carrier acts pointwise on normalized matrix induction. -/
def matrixInductionEquiv {n : ℕ} (C : BlockShape n) :
    letI := D.topology
    ∀ {X : SmoothRep.{0,u,v} ℂ (C.Levi E.Carrier)} {Y : SmoothRep.{0,u,w} ℂ (C.Levi E.Carrier)},
      X.representation.Equiv Y.representation →
      ((D.normalizedParabolicInductionFunctor C).obj X).representation.Equiv
        ((D.normalizedParabolicInductionFunctor C).obj Y).representation := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  intro X Y e
  exact Induction.smoothInducedEquiv (C.parabolic E.Carrier)
    (Langlands.twistEquiv (C.inflateCharacter (D.leviHalfCharacter C)).toMonoidHom
      (Representation.Equiv.mk e.toLinearEquiv
        (fun g => e.isIntertwining' (C.leviProjection E.Carrier g))))

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
local notation "C" => Shahidi.twoBlocks a b ha hb
local notation "θ" => Shahidi.twoBlockLeviContinuousEquiv ha hb E.Carrier

/-- The pair splitting of the indexed tensor is equivariant on the actual Levi. -/
def leviTensorEquiv : letI := D.topology
    ∀ (A : SmoothRep.{0,u,v} ℂ (GeneralLinear a E.Carrier))
      (B : SmoothRep.{0,u,v} ℂ (GeneralLinear b E.Carrier)),
    (binaryLeviTensor D ha hb A B).representation.Equiv
      ((external A.representation B.representation).comp (θ).toMonoidHom) := by
  let := D.topology
  intro A B
  let e := equivOfIso (binaryLeviTensorPullbackIso D ha hb A B)
  refine { toLinearEquiv := e.toLinearEquiv, isIntertwining' := ?_ }
  intro g
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (e.isIntertwining' (θ g)) x
  change e ((binaryLeviTensor D ha hb A B).representation ((θ).symm (θ g)) x) =
    external A.representation B.representation (θ g) (e x) at h
  rw [ContinuousMulEquiv.symm_apply_apply] at h
  exact h

/-- Lift the tensor once, after forming the indexed exterior product. -/
abbrev liftedBinaryInput : letI := D.topology
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier) →
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier) →
    SmoothRep.{0,u,max (u+1) v} ℂ ((C).Levi E.Carrier) := by
  let := D.topology
  exact fun A B => universeLift.{u+1} (binaryLeviTensor D ha hb A B)

theorem liftedBinaryInput_finite : letI := D.topology
    ∀ (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
      (B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)),
    A.HasFiniteLength → B.HasFiniteLength → (liftedBinaryInput.{u,v} D ha hb A B).HasFiniteLength := by
  let := D.topology
  intro A B hA hB
  apply (hasFiniteLength_universeLift_iff.{u+1} (binaryLeviTensor D ha hb A B)).mpr
  let Y : ∀ i, SmoothRep.{0,u,max u v} ℂ (GeneralLinear ((C).size i) E.Carrier) :=
    Fin.cases A (Fin.cases B finZeroElim)
  refine Classification.LeftCuspidalDerivative.hasFiniteLength_externalSmoothObject D
    (by omega) C Y ?_
  intro i
  fin_cases i
  · exact hA
  · exact hB

def liftedBinaryInputEquiv : letI := D.topology
    ∀ (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
      (B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)),
    (liftedBinaryInput.{u,v} D ha hb A B).representation.Equiv
      ((external A.representation B.representation).comp (θ).toMonoidHom) := by
  let := D.topology
  intro A B
  exact (SmoothRep.universeLiftEquiv.{u+1} (binaryLeviTensor D ha hb A B)).symm.trans
    (leviTensorEquiv D ha hb A B)

/-- Induction from the lifted input recovers the original normalized binary product. -/
def liftedBinaryInductionEquiv : letI := D.topology
    ∀ (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
      (B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)),
    ((D.normalizedParabolicInductionFunctor C).obj
      (liftedBinaryInput.{u,v} D ha hb A B)).representation.Equiv
        ((D.binaryNormalizedProductFunctor a b).obj (A,B)).representation := by
  let := D.topology
  intro A B
  exact (matrixInductionEquiv D C
    (SmoothRep.universeLiftEquiv.{u+1} (binaryLeviTensor D ha hb A B)).symm).trans
    (equivOfIso (D.binaryNormalizedProductTwoBlockIso ha hb A B).symm)

end Langlands.Aubert.ActualCutComplex
