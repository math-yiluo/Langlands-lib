import Langlands.Endoscopy.ECR.BlockExchange
import Langlands.Representation.Parabolic.FiniteLengthFunctorProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Twisted normalized Jacquet restriction in symmetric Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear
universe u v w
variable {d m : ℕ} (hd : 0 < d) {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    (D : E.TopologicalData) {F : Type u} [Field F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (hc : letI := D.topology; Continuous σ)

/-- The inverse coordinates intertwine the two descriptions of the Levi action. -/
theorem levi_coordinates_symm (x : Product d m E.Carrier) :
    (pinned hd D σ hσ hc m).levi ((coordinates hd E.Carrier m).symm x) =
      (coordinates hd E.Carrier m).symm (productTwist σ hσ d m x) := by
  apply (coordinates hd E.Carrier m).injective
  rw [in_coordinates σ hσ hd m _ _ ((pinned hd D σ hσ hc m).embedding _),
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

variable (A : letI := D.topology; SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier))

/-- The smooth normalized Jacquet module, with the two outer factors grouped together. -/
def jacquet : letI := D.topology; SmoothRep.{0,v,w} ℂ (Product d m E.Carrier) :=
  letI := D.topology
  SmoothRep.pullback (continuousCoordinates hd E.Carrier m).symm
    ((D.normalizedJacquetFunctor (blocks hd m)).obj A)

theorem jacquet_finite (hA : letI := D.topology; A.HasFiniteLength) :
    letI := D.topology; (jacquet hd D A).HasFiniteLength := by
  let := D.topology
  exact SmoothRep.pullbackFunctor_preservesFiniteLength (continuousCoordinates hd E.Carrier m).symm
    _ (Parabolic.FiniteLengthFunctorAssembly.normalizedJacquetFunctorFiniteLength E D
      _ (blocks hd m) A hA)

theorem jacquet_admissible (hA : letI := D.topology; A.HasFiniteLength) :
    letI := D.topology; (jacquet hd D A).IsAdmissible := by
  let := D.topology
  exact isAdmissible_comp_continuousMulEquiv _ (continuousCoordinates hd E.Carrier m).symm
    ((finiteLengthAdmissibility E D).2 _ (blocks hd m) _
      (Parabolic.FiniteLengthFunctorAssembly.normalizedJacquetFunctorFiniteLength E D
        _ (blocks hd m) A hA))

variable (T : letI := D.topology; TwistedExtension (glTwist σ (d+m+d) hσ) A.representation)

/-- The actual quotient involution, now for the product twist. -/
def jacquetExtension : letI := D.topology
    TwistedExtension (productTwist σ hσ d m) (jacquet hd D A).representation :=
  letI := D.topology
  ((pinned hd D σ hσ hc m).jacquet T).pullback (coordinates hd E.Carrier m).symm.toMonoidHom
    (levi_coordinates_symm hd D σ hσ hc)

@[simp] theorem jacquetExtension_mk : letI := D.topology
    ∀ v : A, (jacquetExtension hd D σ hσ hc A T).op ((blocks hd m).jacquetMk A.representation v) =
      (blocks hd m).jacquetMk A.representation (T.op v) := by
  let := D.topology
  intro v
  rfl

end Langlands.Endoscopy.ECR.SymmetricBlocks
