import Langlands.Endoscopy.TwistedTransferFactor.Raw

/-! # Relative tests for covariance of the absolute factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)

/-- Test a multiplier using the relative product on matches alone. -/
def RatioLaw (R : RelativeTerms F (N.Pairs E)) (n : Convention)
    (m : rationalPoints E.C.toGrp → rationalPoints G → ℂˣ) : Prop :=
  ∀ (y z : N.Pairs E) c x,
    geometricConjugate φ (E.includeCenter c * y.val.1.val) z.val.1.val →
    (rationalTwist α).conj x y.val.2 = z.val.2 → R.relative n z y = m c x

/-- Covariance on all regular points, including nonmatching pairs. -/
def RawLaw (m : rationalPoints E.C.toGrp → rationalPoints G → ℂˣ)
    (Δ : Regular φ → Regular α → ℂ) : Prop :=
  ∀ (δ ε : Regular φ) c, geometricConjugate φ (E.includeCenter c * δ.val) ε.val →
    ∀ (p q : Regular α) x, (rationalTwist α).conj x p.val = q.val →
      Δ ε q = (m c x : ℂ) * Δ δ p

/-- Character laws before and after restoring the discriminant. The pointwise test
also applies to geometric source conjugacy with no rational conjugator. -/
def CovarianceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
    (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (R : RelativeTerms F (N.Pairs E)) (n : Convention),
    (∀ [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
      (D : Source α) (S : Stable E) b, IsAbsolute R n b →
      (Transfer.FactorLaw N D S b ↔ RatioLaw N E R n (fun c x => (S.χ c)⁻¹ * D.ω x))) ∧
    ∀ Δ, IsRaw N E hG hα R n Δ →
      (∀ (δ ε : Regular φ) (p q : Regular α) (c : rationalPoints E.C.toGrp) (a : ℂˣ),
        geometricConjugate φ (E.includeCenter c * δ.val) ε.val → geometricConjugate α p.val q.val →
        (Δ ε q = (a : ℂ) * Δ δ p ↔
          ∀ (hp : p.val ∈ N.locus E δ) (hq : q.val ∈ N.locus E ε),
            R.relative n ⟨(ε, q.val), hq⟩ ⟨(δ, p.val), hp⟩ = a)) ∧
      ∀ m, RawLaw E m Δ ↔ RatioLaw N E R n m

end Langlands.Endoscopy.TwistedTransferFactor
