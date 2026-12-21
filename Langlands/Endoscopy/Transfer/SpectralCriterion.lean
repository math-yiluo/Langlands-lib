import Langlands.Endoscopy.Transfer.Unramified

/-! # The spherical spectral criterion on orbital-integral quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Spherical
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Hecke
open scoped SimultaneousTransfer.PointInstances
universe u v w

/-- Restrict a distribution on an orbital-integral quotient to a linear family of tests. -/
def restrict {X : Type*} [AddCommGroup X] [Module ℂ X] (P : Tests.{u,u})
    (a : X →ₗ[ℂ] P.Test) (d : P.Q →ₗ[ℂ] ℂ) : X →ₗ[ℂ] ℂ := d.comp (P.classOf.comp a)

/-- On the spherical tests, the stable distribution and its pullback by geometric
transfer are given by one functional on the common Satake algebra. -/
def Commutes {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {P Q : Tests.{u,u}} (T : P.Q →ₗ[ℂ] Q.Q) (l r : X →ₗ[ℂ] P.Test) (a : Y →ₗ[ℂ] Q.Test)
    {C : Type v} [CommRing C] [Algebra ℂ C] (i : X →ₗ[ℂ] C) (j : Y →ₗ[ℂ] C)
    (d : Q.Q →ₗ[ℂ] ℂ) : Prop :=
  ∃ e : C →ₗ[ℂ] ℂ, restrict Q a d = e.comp j ∧
    restrict P l (d.comp T) = e.comp i ∧ restrict P r (d.comp T) = e.comp i

/-- Spectral reformulation of spherical matching, under geometric transfer,
determination by the matching rows and separation by stable distributions. -/
def SpectralCriterionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (B : Factors N D S), N.CompatibleMeasures D S →
    ∀ (hc : D.Converges) (kc : S.Converges) (R : ∀ δ : N.rows E, N.Representatives E δ.val)
      (T : (D.tests hc).Q →ₗ[ℂ] (S.tests kc).Q),
    (B.matching hc kc R).IsTransfer T → (B.matching hc kc R).Determines →
    ∀ (Z : Type w) (d : Z → (S.tests kc).Q →ₗ[ℂ] ℂ),
    (∀ x : (S.tests kc).Q, (∀ z, d z x = 0) → x = 0) →
    ∀ (U : SourceLevel D) (V : AuxiliaryLevel S) (A : Actions V)
      (r : U.algebra →ₗ[ℂ] SchwartzBruhat (rationalPoints G)), U.RightAction r →
    ∀ (C : Type v) [CommRing C] [Algebra ℂ C] (i : U.algebra →ₐ[ℂ] C) (j : V.algebra →ₐ[ℂ] C),
    Function.Surjective j →
    let P := D.tests hc
    let Q := S.tests kc
    (∀ f g, Matches B f g ↔ T (P.classOf f) = Q.classOf g) ∧
    (∀ f g, Matches B f g ↔ ∀ z, d z (T (P.classOf f)) = d z (Q.classOf g)) ∧
    (UnitMatches B U A ↔ ∀ z, restrict P U.test ((d z).comp T) 1 = restrict Q A.left (d z) 1) ∧
    (Compatible B U A r i j ↔
      (∀ h k, i h = j k → A.left k = A.right k) ∧
      ∀ z, Commutes (P := P) (Q := Q) T U.test r A.left i.toLinearMap j.toLinearMap (d z)) ∧
    (∀ b : U.algebra →ₗ[ℂ] V.algebra, (∀ h, j (b h) = i h) →
      ∀ e : Q.Q →ₗ[ℂ] ℂ,
      Commutes (P := P) (Q := Q) T U.test r A.left i.toLinearMap j.toLinearMap e ↔
        (∀ k, j k = 0 → restrict Q A.left e k = 0) ∧
        restrict P U.test (e.comp T) = (restrict Q A.left e).comp b ∧
        restrict P r (e.comp T) = (restrict Q A.left e).comp b)

end Langlands.Endoscopy.Transfer.Spherical
