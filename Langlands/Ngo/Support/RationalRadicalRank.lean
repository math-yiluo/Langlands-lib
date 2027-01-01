import Langlands.Ngo.Support.RadicalRankClosedTest
import Langlands.Ngo.Support.ClosedPolarizedCaps

/-! # Radical quotient dimension at a rational point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.Perverse Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Compute the quotient by the radical on the rational fibre of a smooth
family from the push along a geometric Chevalley quotient. -/
def RationalRadicalRankStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (S P : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    (f : P ⟶ S) (d : ℕ) [SmoothOfRelativeDimension d f.left] (r : point K ⟶ S)
    (P₀ : CommGroupScheme (Spec (.of K))) [LocallyOfFiniteType P₀.X.hom] [QuasiCompact P₀.X.hom]
    [IsSeparated P₀.X.hom] [GeometricallyConnected P₀.X.hom]
    (h : P₀.X ⟶ P) (sf : IsPullback h (toPoint P₀.X) f r)
    (B : AbelianScheme (Spec (.of K))) (e : ℕ) (π : P₀ ⟶ B.toCommGroupScheme),
    B.HasRelativeDimension e → AbelianScheme.IsGeometricChevalleyQuotient P₀ B π →
    (∀ D : LineBundle B.X.left, D.IsAmple →
      ∃ s : CupTwistIso ℓ B.X, cupChernPower ℓ B.X s D e ≠ 0) →
    ∀ ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj (relativeHomology ℓ f d)),
      HasRationalRadical ℓ sf d e π.toMul.hom.hom ω →
        HasRadicalQuotientRank ω (r.left (closedPoint K)) (2 * e)

end Langlands.Ngo.Support
