import Langlands.Endoscopy.Transfer.Unramified
import Langlands.Endoscopy.Transfer.TwistedNormalization

/-! # The unit equation with neutral centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open Spherical TwistedTransferFactor
open scoped SimultaneousTransfer.PointInstances
universe u

/-- Compare the spherical units and raw matching with the equation of MW I.2.4.
The discriminant-free factor `b` has the prescribed ratios and agrees with the
chart factor at one pair if pairs exist. -/
def UnitNormalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (B : Factors N D S)
    (U : SourceLevel D) (V : AuxiliaryLevel S) (A : Actions V),
    (∀ x, U.test 1 x = (U.K : Set (rationalPoints G)).indicator (fun _ => (1 : ℂ)) x) ∧
    (∀ c z, z ∈ V.L → A.unit.val (E.includeCenter c * z) = ((S.χ c)⁻¹ : ℂˣ).val) ∧
    (∀ y, A.unit.val y ≠ 0 ↔ ∃ c, ∃ z ∈ V.L, E.includeCenter c * z = y) ∧
    (∀ g, V.IsUnit g ↔ g = A.unit) ∧
    (∀ δ, ∀ x ∈ N.locus E δ, (rationalTwist α).centralizer x ≤ D.ω.ker) ∧
    ∀ (P : RelativeTerms F (N.Pairs E)) (n : Convention) (b : N.Pairs E → ℂˣ),
      RelativeAgreement B.relative P n → IsAbsolute P n b →
      (Nonempty (N.Pairs E) → ∃ o, B.Δ o = b o) →
      B.Δ = b ∧
      ∀ (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ),
        (∀ x, f x = (U.K : Set (rationalPoints G)).indicator (fun _ => (1 : ℂ)) x) →
        V.IsUnit g →
        (UnitMatches B U A ↔ N.CompatibleMeasures D S ∧
          ∀ δ : N.rows E, Nonempty (N.Representatives E δ.val) ∧
            ∀ (R : N.Representatives E δ.val) (T : StableRepresentatives φ δ.val),
              sqrtDiscriminant θ (E.project δ.val.val) * stableOrbitalIntegral S δ.val T g =
                N.twistRoot * ∑ p ∈ R.reps, N.extend E b δ.val p.val *
                  ((D.index p : ℂ)⁻¹ * (sqrtDiscriminant α p.val *
                    orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f)))

end Langlands.Endoscopy.Transfer.UnitLemma
