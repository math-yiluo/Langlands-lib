import Langlands.Endoscopy.TwistedGL.LeviNormalization
import Langlands.Endoscopy.WhittakerTwist

/-! # From the normalization at zero to the standard module -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

/-- The tempered case at the given rank, with the same character and measure.
Only the parameter zero appears in the Whittaker equation. -/
def HasTemperedComparison {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) (n : ℕ) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let T := F.canonicalTopologicalData
  ∀ (D : BlockShape n) (π' π : Blocks.{u,max u v} T D)
    (w : Equiv.Perm (Fin D.length)) (e : BlockEquivalences T D π' π),
    (∀ i, (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
      T.IsTempered (π i).representation) →
    IsLeviNormalized.{u,v,z} F c hc hcont ψ D π' π w e →
    WhittakerAtZero.{u,v,z} F c hc hcont ψ ν D π' π w e

/-- A Whittaker-normalized twist exists and every such normalization has
operator `U`, which is involutive. -/
def IsWhittakerOperator {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (θ : G ≃* G) (I : Representation ℂ G V) (N : Subgroup G) (χ : N →* ℂˣ)
    (U : V ≃ₗ[ℂ] V) : Prop :=
  Function.Involutive U ∧
  (∃ Ω : functionals N χ I, Nonempty (WhittakerTwist θ I Ω)) ∧
  ∀ (Ω : functionals N χ I) (S : WhittakerTwist θ I Ω), S.op = U

set_option maxHeartbeats 1200000 in
/-- The Whittaker equation at zero identifies the upper operator with the
Whittaker twist on the standard induction. -/
def StandardWhittakerStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)
    (s : Fin D.length → ℂ) (w : Equiv.Perm (Fin D.length))
    (e : BlockEquivalences F.canonicalTopologicalData D π' π),
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    (∀ x, ψ (c x) = ψ x) →
    (∀ i, (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
      T.IsTempered (π i).representation) →
    Antitone (fun i => (s i).re) → (∀ i, (s i).im = 0) →
    WhittakerAtZero.{u,v,z} F c hc hcont ψ ν D π' π w e →
    ∀ U, IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π s w e U →
      IsWhittakerOperator (glTwist c n hc) (induced T D π s).representation
        (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n) U

end Langlands.Endoscopy.TwistedGL
