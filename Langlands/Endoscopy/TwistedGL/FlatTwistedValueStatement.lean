import Langlands.Endoscopy.TwistedGL.FlatWhittakerStatement
import Langlands.Endoscopy.TwistedGL.MainDiagramStatement

/-! # The upper twisted operator in the compact model -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining

universe u v z

set_option maxHeartbeats 1000000 in
/-- A twisted value on an ordered real induction of tempered blocks extends to
the full complex parameter line by a single fixed compact model operator. -/
def FlatTwistedValueStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)
    (s : Fin D.length → ℂ) (w : Equiv.Perm (Fin D.length))
    (e : BlockEquivalences F.canonicalTopologicalData D π' π),
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let I := fun t => (induced T D π t).representation
    let H := fun t => IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π t w e
    (∀ i, (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
      T.IsTempered (π i).representation) →
    Antitone (fun i => (s i).re) → (∀ i, (s i).im = 0) →
    ∀ U, H s U → ∃ W, H 0 W ∧ flatOperator W s = U ∧
      ∀ z : ℂ, H (z • s) (flatOperator W (z • s)) ∧
        ∀ g f, flatOperator W (z • s) (I (z • s) g f) =
          I (z • s) (glTwist c n hc g) (flatOperator W (z • s) f)

end Langlands.Endoscopy.TwistedGL
