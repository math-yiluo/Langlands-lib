import Langlands.Endoscopy.Transfer.TwistedNormalization
import Langlands.Endoscopy.TwistedTransferFactor.FactorLaws

/-! # Assembly of corrected twisted factors for simultaneous transfer

In `TwistedAssemblyStatement` the factor laws and the raw factor comparison concern geometric
data with `TransferFactor.Toral.IsTorusCorrespondence`. The construction for abstract
relative terms in the first clause is independent of this input.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor
open scoped SimultaneousTransfer.PointInstances

universe u

/-- Retain every root orbit and argument. In the renormalized convention
apply the inverse character to that argument. -/
def conventionRoots {F : Type u} [Field F] (n : Convention) (r : RootProduct F) : RootProduct F :=
  match n with
  | .prime => r
  | .renormalized =>
    { Orbit := r.Orbit
      term := fun i => { r.term i with χ := (r.term i).χ⁻¹ } }

/-- Combine the separate splitting and third terms into the joint pairing of
a `Bifactor`, then identify exactly which raw factors are realized on the
source and stable spaces with the prescribed characters. -/
def TwistedAssemblyStatement : Prop :=
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {P : Type u} (R : RelativeTerms F P)
    (n : Convention), ∃ B : Bifactor F P,
      (∀ x, B.roots x = conventionRoots n (R.data.roots x)) ∧
      (∀ x y, B.relative x y = R.relative n x y)) ∧
  (RawStatement.{u} → FactorLawsStatement.{u} → TwistedNormalizationStatement.{u} →
    ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
      [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
      {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
      (M : GeometricDatum N E) (X : M.Terms) (L : ∀ y : N.Pairs E, M.SourceData y.val.2),
      X.AlongOrbits L → (∀ y, (L y).Normalized) →
      ∀ (n : Convention) (D : Source α) (S : Stable E), D.ω = M.omega n → S.χ = M.lambda n →
      let R := X.relativeTerms
      ∃ B : Bifactor F (N.Pairs E),
        (∀ x, B.roots x = conventionRoots n (R.data.roots x)) ∧ RelativeAgreement B R n ∧
        (R.data.Transitive ↔ ∃ A : Factors N D S, A.relative = B) ∧
        ∀ Δ, IsRaw N E M.reductive M.finiteOrder R n Δ ↔
          ∃ A : Factors N D S, A.relative = B ∧ rawFactor A = Δ ∧
            ∀ f g, Matches A f g ↔ MatchesWith N D S Δ f g)

end Langlands.Endoscopy.Transfer
