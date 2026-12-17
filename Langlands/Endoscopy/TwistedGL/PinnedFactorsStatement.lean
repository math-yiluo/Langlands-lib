import Langlands.Endoscopy.TwistedGL.PinnedPullback
import Langlands.Endoscopy.TwistedGL.OrderedBlocks
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-! # Pinned transport of the normalizing factors on twisted GL -/

namespace Langlands.Endoscopy.TwistedGL

open HarmonicAnalysis GeneralLinear NormalizedIntertwining _root_.Polynomial

universe u v z

/-- Reversing both the indexing order and the two members of each inversion. -/
def thetaPairs {r : ℕ} {α : Type*} (f : Fin r → Fin r → α) (i j : Fin r) : α :=
  f j.rev i.rev

/-- The pinned twist and interchange of the two blocks preserve the epsilon
monomial for a fixed invariant character. The transported inversion data give
identical numerator and denominator products at the negative reversed parameter. -/
def PinnedFactorsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1),
    let T := F.canonicalTopologicalData
    letI := T.topology
    letI := NormalizedIntertwining.isTopologicalRing T
    letI (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
      T.generalLinearTopologicalGroup n
    ∀ (hcont : Continuous c) (ψ : UnitaryAdditiveCharacter F.Carrier)
      (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ),
      (∀ x, ψ (c x) = ψ x) →
      (∀ {n m : ℕ} (_ : 0 < n) (_ : 0 < m)
        (π : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier))
        (τ : SmoothRep.{0,u,max u v} ℂ (GeneralLinear m F.Carrier)) (a : ℂˣ × ℤ),
        π.representation.IsIrreducible → π.IsAdmissible → T.IsTempered π.representation →
        τ.representation.IsIrreducible → τ.IsAdmissible → T.IsTempered τ.representation →
        IsBlockPairEpsilonFactor.{u,v} F ψ ν π τ.contragredient a →
        IsBlockPairEpsilonFactor.{u,v} F ψ ν
          (SmoothRep.pullback (glTwistContinuous c m hc hcont) τ)
          (SmoothRep.pullback (glTwistContinuous c n hc hcont) π).contragredient a) ∧
      ∀ {n : ℕ} (B : BlockShape n) (π : Blocks.{u,max u v} T B)
        (σ : Equiv.Perm (Fin B.length)) (L : Fin B.length → Fin B.length → ℂ[X])
        (e : Fin B.length → Fin B.length → ℂˣ × ℤ),
        (∀ i, (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
          T.IsTempered (π i).representation) →
        IsInversionPairFactors.{u,v} F ψ ν (B := B) σ π L e →
        IsInversionPairFactors.{u,v} F ψ ν (B := B.reverse) (thetaWeyl σ)
          (thetaBlocks F c hc hcont B π) (thetaPairs L) (thetaPairs e) ∧
        ∀ s : Fin B.length → ℂ,
          normalizingNumerator T (thetaWeyl σ) (thetaPairs L) (thetaParameter s) =
            normalizingNumerator T σ L s ∧
          normalizingDenominator T (thetaWeyl σ) (thetaPairs L) (thetaPairs e) (thetaParameter s) =
            normalizingDenominator T σ L e s

end Langlands.Endoscopy.TwistedGL
