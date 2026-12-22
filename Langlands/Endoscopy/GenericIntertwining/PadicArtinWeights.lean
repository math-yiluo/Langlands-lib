import Langlands.Endoscopy.GenericIntertwining.LeviDeterminant
import Langlands.Endoscopy.Parameter.CommonClosurePair
import Langlands.Correspondence.BaseReciprocityCandidate

/-! # Weights of Artin factors above minus one -/

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure Correspondence Parameter

universe u v t

/-- The norm diagonal disappears at a lift of minus one. In the Artin
convention one reads the weights from the parameter at the inverse lift.
For the bottom field this inverse still lies over minus one. -/
def PadicArtinWeightsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F),
    (∀ w : weilSubgroup F (baseExtension F), reciprocityUnits F e (baseExtension F) w = -1 →
      reciprocityHom F (baseReciprocityCandidate F e) w⁻¹.val = -1) ∧
    ∀ (E : Extension F) (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
      (geometricNorm F E).diagonal w⁻¹ = 1 ∧
      ∀ {n : ℕ} (φ : LRep .nonarchimedean (weilSubgroup F E) n)
        {T : Type t} [AddCommGroup T] (τ : T →+ Additive ℂˣ) (s : Finset T)
        (f : Fin n ≃ ↥s) (C U : ComplexGL n),
        φ.val (w⁻¹, 1) = C * U * C⁻¹ → U.val.IsUpperTriangular →
        (∀ i, U.val i i = ((τ (f i).val).toMul : ℂ)) →
        LiftScalar.HasWeights ((artinFactorPair.{u,v} F E φ).representation w) τ s

end Langlands.Endoscopy.GenericIntertwining
