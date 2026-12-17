import Langlands.Endoscopy.GLTwist
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-! # Pinned transport of the ordered pair L-polynomial -/

namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis NormalizedIntertwining _root_.Polynomial

universe u v z

/-- The pair L-polynomial of `π × σᵛ` is also the one for `θσ × (θπ)ᵛ`,
where `θ` is pullback by the pinned twist with a common field involution.
This is the local-factor transport used in AGIKMS §2.4 for twisted GL. -/
def PinnedPairTransport : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1),
  letI := F.canonicalTopologicalData.topology
  letI := NormalizedIntertwining.isTopologicalRing F.canonicalTopologicalData
  letI (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
    F.canonicalTopologicalData.generalLinearTopologicalGroup n
  ∀ (hcont : Continuous c) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n m : ℕ} (_ : 0 < n) (_ : 0 < m)
    (π : SmoothRep.{0, u, max u v} ℂ (GeneralLinear n F.Carrier))
    (σ : SmoothRep.{0, u, max u v} ℂ (GeneralLinear m F.Carrier)) (P : ℂ[X]),
    π.representation.IsIrreducible → F.canonicalTopologicalData.IsTempered π.representation →
    σ.representation.IsIrreducible → F.canonicalTopologicalData.IsTempered σ.representation →
    IsBlockPairLPolynomial.{u,v} F ψ ν π σ.contragredient P →
    IsBlockPairLPolynomial.{u,v} F ψ ν
      (SmoothRep.pullback (glTwistContinuous c m hc hcont) σ)
      (SmoothRep.pullback (glTwistContinuous c n hc hcont) π).contragredient P

end Langlands.Endoscopy.GenericIntertwining
