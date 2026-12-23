import Langlands.Endoscopy.TwistedTransferFactor.Raw

/-! # Twisted absolute factors and the simultaneous transfer convention -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor
open scoped SimultaneousTransfer.PointInstances
universe u

/-- Agreement of the joint pairing and root product with the corrected relative
product. The latter includes the separate splitting invariant. -/
def RelativeAgreement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {P : Type u}
    (B : Bifactor F P) (R : RelativeTerms F P) (n : Convention) : Prop :=
  ∀ x y, B.relative x y = R.relative n x y

/-- Identify the corrected raw factors in the simultaneous transfer convention.
Construct its factor data with any prescribed scalar. Compare matching for
every raw normalization, including when there is no matching pair. -/
def TwistedNormalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J)
    (N : NormData α θ) (D : Source α) (E : Auxiliary θ φ) (S : Stable E)
    (R : RelativeTerms F (N.Pairs E)) (n : Convention),
    (∀ (B : Bifactor F (N.Pairs E)), RelativeAgreement B R n →
      ∀ (b : N.Pairs E → ℂˣ), IsAbsolute R n b → FactorLaw N D S b →
      ∀ e : ℂˣ, ∃ A : Factors N D S, A.relative = B ∧
        (∀ x, N.twistRoot * (A.Δ x : ℂ) = (e : ℂ) * (b x : ℂ)) ∧
        rawFactor A = coefficient N E b e) ∧
    ∀ A : Factors N D S,
      (IsRaw N E D.reductive D.finiteOrder R n (rawFactor A) ↔ RelativeAgreement A.relative R n) ∧
      (RelativeAgreement A.relative R n → ∀ Δ, IsRaw N E D.reductive D.finiteOrder R n Δ →
        (∃ c : ℂˣ, Δ = (c : ℂ) • rawFactor A ∧
          ∀ f (g : E.testSpace S.χ), Matches A f g ↔ MatchesWith N D S Δ f ((c : ℂ) • g)) ∧
        ((∀ f, ∃ g, Matches A f g) ↔ (∀ f, ∃ g, MatchesWith N D S Δ f g)))

end Langlands.Endoscopy.Transfer
