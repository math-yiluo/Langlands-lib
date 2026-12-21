import Langlands.Endoscopy.Transfer.Spherical

/-! # Matching of spherical tests with the same Satake image -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Spherical
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Hecke
open scoped SimultaneousTransfer.PointInstances
universe u v

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
  {D : Source α} {S : Stable E} (B : Factors N D S) (U : SourceLevel D) {V : AuxiliaryLevel S}
  (A : Actions V) (r : U.algebra →ₗ[ℂ] SchwartzBruhat (rationalPoints G))

/-- Transfer of the two units, including the central character on the target. -/
def UnitMatches : Prop := Matches B (U.test 1) A.unit

/-- The two convolutions upstairs coincide, and give a common transfer for the
left and right source convolutions when `U.RightAction r` holds. -/
def PairMatches (h : U.algebra) (k : V.algebra) : Prop :=
  A.left k = A.right k ∧ Matches B (U.test h) (A.left k) ∧ Matches B (r h) (A.left k)

/-- Apply the spherical matching relation to all lifts of a common image. In the
unramified application the two maps are Satake transforms followed by restriction. -/
def Compatible {C : Type v} [CommRing C] [Algebra ℂ C]
    (i : U.algebra →ₐ[ℂ] C) (j : V.algebra →ₐ[ℂ] C) : Prop :=
  ∀ h k, i h = j k → PairMatches B U A r h k

/-- Normalized equations on the ambient-regular rows for one family of source
transversals and both actions. -/
def Normalized (hc : D.Converges) (kc : S.Converges)
    (R : ∀ δ : N.rows E, N.Representatives E δ.val) (h : U.algebra) (k : V.algebra) : Prop :=
  A.left k = A.right k ∧ ∀ δ : N.rows E,
    (S.tests kc).orbital δ.val (A.left k) = (B.matching hc kc R).row δ (U.test h) ∧
    (S.tests kc).orbital δ.val (A.left k) = (B.matching hc kc R).row δ (r h)

end Data

/-- Reductions for the unit and the full spherical identity of MW I.6.4. -/
def UnramifiedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (B : Factors N D S), N.CompatibleMeasures D S →
    ∀ (hc : D.Converges) (kc : S.Converges) (R : ∀ δ : N.rows E, N.Representatives E δ.val)
      (U : SourceLevel D) (V : AuxiliaryLevel S) (A : Actions V)
      (r : U.algebra →ₗ[ℂ] SchwartzBruhat (rationalPoints G)), U.RightAction r →
    ∀ (C : Type v) [CommRing C] [Algebra ℂ C] (i : U.algebra →ₐ[ℂ] C) (j : V.algebra →ₐ[ℂ] C),
    let P := Normalized B U A r hc kc R
    (UnitMatches B U A ↔ P 1 1) ∧
    (∀ h k, PairMatches B U A r h k ↔ P h k) ∧
    (Compatible B U A r i j ↔ ∀ h k, i h = j k → P h k) ∧
    (Function.Surjective j → ∃ b : U.algebra →ₗ[ℂ] V.algebra, ∀ h, j (b h) = i h) ∧
    (∀ b : U.algebra →ₗ[ℂ] V.algebra, (∀ h, j (b h) = i h) →
      (Compatible B U A r i j ↔
        (∀ x, let l := HeckeAlgebra.Corner.doubleCoset U.K U.compact D.dg x
              P l (b l)) ∧ ∀ k, j k = 0 → P 0 k)) ∧
    (Compatible B U A r i j → UnitMatches B U A ∧
      (∀ b : U.algebra →ₐ[ℂ] V.algebra, j.comp b = i → ∀ h, PairMatches B U A r h (b h)) ∧
      (∀ k l, j k = j l → ∀ δ : N.rows E,
        (S.tests kc).orbital δ.val (A.left k) = (S.tests kc).orbital δ.val (A.left l)) ∧
      (Function.Surjective j → ∃! t : C →ₗ[ℂ] (N.rows E → ℂ),
        (∀ k (δ : N.rows E), t (j k) δ = (S.tests kc).orbital δ.val (A.left k)) ∧
        ∀ h (δ : N.rows E), t (i h) δ = (B.matching hc kc R).row δ (U.test h) ∧
          t (i h) δ = (B.matching hc kc R).row δ (r h)))

end Langlands.Endoscopy.Transfer.Spherical
