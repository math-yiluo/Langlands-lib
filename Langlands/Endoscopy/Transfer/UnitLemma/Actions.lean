import Langlands.Endoscopy.Transfer.Unramified

/-! # Unit matching inside the two spherical actions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Spherical
open scoped SimultaneousTransfer.PointInstances
universe u v

/-- Both actions at the unit, and the remaining part of spherical matching
after extracting the unit identity, with no surjectivity requirement. -/
def UnitActionsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (B : Factors N D S)
    (U : SourceLevel D) (V : AuxiliaryLevel S) (A : Actions V),
    (∃! r, U.RightAction r) ∧
    ∀ r, U.RightAction r →
      (∀ (h : U.algebra) y, r h y = ((D.ω ((rationalPoints.mapEquiv α).symm y))⁻¹ : ℂˣ).val *
        h ((rationalPoints.mapEquiv α).symm y)) ∧
      r 1 = U.test 1 ∧ A.left 1 = A.unit ∧ A.right 1 = A.unit ∧
      (∀ c z, z ∈ V.L → (A.right 1).val (E.includeCenter c * z) = ((S.χ c)⁻¹ : ℂˣ).val) ∧
      ((∀ c, E.includeCenter c = 1) → ∀ y, A.unit.val y =
        (V.L : Set (rationalPoints J)).indicator (fun _ => (1 : ℂ)) y) ∧
      (UnitMatches B U A ↔ PairMatches B U A r 1 1) ∧
      ∀ (hc : D.Converges) (kc : S.Converges) (R : ∀ δ : N.rows E, N.Representatives E δ.val)
        (C : Type v) [CommRing C] [Algebra ℂ C] (i : U.algebra →ₐ[ℂ] C) (j : V.algebra →ₐ[ℂ] C),
        (UnitMatches B U A ↔ N.CompatibleMeasures D S ∧ Normalized B U A r hc kc R 1 1) ∧
        (Compatible B U A r i j ↔ UnitMatches B U A ∧
          ∀ h k, i h = j k → U.test h 1 = 0 → PairMatches B U A r h k)

end Langlands.Endoscopy.Transfer.UnitLemma
