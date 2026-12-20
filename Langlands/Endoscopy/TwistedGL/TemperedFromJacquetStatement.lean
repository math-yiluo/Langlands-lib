import Langlands.Endoscopy.GenericIntertwining.BlockJacquetStatement
import Langlands.Endoscopy.GenericIntertwining.BlockTwistedStatement
import Langlands.Endoscopy.TwistedGL.StandardWhittakerStatement

/-! # The tempered normalization from the Jacquet comparison -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining
open GenericIntertwining.BlockModels

universe u v z

/-- The Jacquet existence theorem and the normalized intertwining equation
at zero imply the Whittaker equation for the full twisted operator at zero. -/
def TemperedFromJacquetStatement : Prop :=
  JacquetExistence.{u,max u v} → TwistedWhittaker.{u,v,z} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → (∀ x, ψ (c x) = ψ x) →
    HasTemperedComparison.{u,v,z} F c hc hcont ψ ν n

end Langlands.Endoscopy.TwistedGL
