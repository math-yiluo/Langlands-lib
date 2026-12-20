import Langlands.Ngo.Counting.PicardPoints

/-! # Transport of local Picard points between valued coefficient fields -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

universe u

variable {F L E : Type u} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]

/-- Pullback of points along the map of spectra induced by a coefficient isomorphism. -/
def rationalTransport (G : GroupScheme (Spec (CommRingCat.of F))) (e : L ≃ₐ[F] E) :
    rationalPoints (baseChanged F L G) ≃* rationalPoints (baseChanged F E G) :=
  ((baseChangeCoeffEquiv F L G).trans
    (G.affinePointFunctor.mapIso (CommAlgCat.isoMk e)).groupIsoToMulEquiv).trans
    (baseChangeCoeffEquiv F E G).symm

variable [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
  [ValuativeExtension F L] [ValuativeExtension F E]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A map of quotients is induced by the indicated coefficient isomorphism. -/
def MatchesTransport (M : IntegralModel ↥𝒪[F] F J.toGrp) (e : L ≃ₐ[F] E)
    (q : PicardPoints M L ≃* PicardPoints M E) : Prop :=
  ∀ a, q (picardClass M L a) = picardClass M E (rationalTransport J.toGrp e a)

/-- An isomorphism identifying the valuation rings transports the local Picard
quotient uniquely, compatibly with conjugation and projection between models. -/
def PicardTransportStatement : Prop :=
  ∀ {F L E : Type u} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
    [ValuativeExtension F L] [ValuativeExtension F E]
    {J : CommGroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F J.toGrp)
    (e : L ≃ₐ[F] E),
    (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) →
    (∀ a, rationalTransport J.toGrp e (rationalExtend F L J.toGrp a) =
      rationalExtend F E J.toGrp a) ∧
    (∀ a, rationalTransport J.toGrp e a ∈ (M.baseChangeValued E).integralPoints ↔
      a ∈ (M.baseChangeValued L).integralPoints) ∧
    ∃ q, MatchesTransport M e q ∧ (∀ q', MatchesTransport M e q' → q' = q) ∧
      (∀ (σ : L ≃ₐ[F] L) (τ : E ≃ₐ[F] E), (∀ z, e (σ z) = τ (e z)) →
        ∀ hσ hτ x, q (picardAut M L σ hσ x) = picardAut M E τ hτ (q x)) ∧
      ∀ (N : IntegralModel ↥𝒪[F] F J.toGrp)
        (p : PicardPoints M L →* PicardPoints N L) (r : PicardPoints M E →* PicardPoints N E),
        (∀ a, p (picardClass M L a) = picardClass N L a) →
        (∀ a, r (picardClass M E a) = picardClass N E a) →
        ∀ q', MatchesTransport N e q' → ∀ x, q' (p x) = r (q x)

end Langlands.Ngo.Counting
