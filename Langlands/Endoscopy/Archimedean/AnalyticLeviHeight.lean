import Langlands.Endoscopy.Archimedean.LeviSpectralHeights

/-! # Spectral heights on the Levi subgroup used for induction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean
open SimultaneousTransfer MW
open scoped SimultaneousTransfer.PointInstances
attribute [local instance] leviRealAffine

universe y

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left] {θ : G ≅ G}
  {A : LeviSpace θ} {n : ℕ} {D : SplitChart A n}
  {J : Subgroup (rationalPoints G)} {Y : Type y}

/-- A model of the embedded twisted Levi on a subgroup of real points. -/
structure IsLeviModel (A : LeviSpace θ) (B : TwistedSpace J Y) (embed : Y → rationalPoints G) : Prop where
  subgroup : J = A.points
  origin : ∃ y, embed y = A.origin.z
  left : ∀ x y, embed (B.left x y) = (rationalTwist θ).left x.val (embed y)
  right : ∀ y x, embed (B.right y x) = (rationalTwist θ).right (embed y) x.val

/-- The two height functions in an analytic model agree with the heights in
rational coordinates whenever the embedded points agree. -/
def SplitChart.RealHeight.Realizes (K : D.RealHeight) (B : TwistedSpace J Y)
    (embed : Y → rationalPoints G) (T : Height B n) : Prop :=
  (∀ (x : J) z, x.val = rationalPoints.map A.m z → T.group x = K.spectral.group z) ∧
  (∀ y z, embed y = leviPoint A z → T.space y = K.spectral.space z)

/-- In a real subgroup model, rational coordinates are a topological group
isomorphism on the ordinary Levi and a bijection on the space. The two
coordinate rules then determine a unique spectral height. -/
def AnalyticLeviHeightStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left] {θ : G ≅ G}
    (A : LeviSpace θ) {J : Subgroup (rationalPoints G)} {Y : Type y}
    (B : TwistedSpace J Y) (embed : Y → rationalPoints G), IsLeviModel A B embed →
      (∃ e : J ≃ₜ* rationalPoints A.M, ∀ x : J, x.val = rationalPoints.map A.m (e x)) ∧
      (∃ f : Y ≃ rationalPoints A.M, ∀ y, embed y = leviPoint A (f y)) ∧
      ∀ {n : ℕ} {D : SplitChart A n} (K : D.RealHeight), ∃! T, K.Realizes B embed T

end Langlands.Endoscopy.Archimedean
