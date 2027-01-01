import Langlands.Endoscopy.Archimedean.LeviHeightExtension
import Langlands.Endoscopy.Archimedean.LeviHeightNormalization
import Langlands.Endoscopy.Archimedean.LeviParameterTransport

/-! # Compatible spectral heights on the real twisted Levi spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean
open SimultaneousTransfer MW MW.LeviSpace PW
open scoped SimultaneousTransfer.PointInstances

universe l

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
  {A B : LeviSpace θ} {n m : ℕ}

theorem leviRealAffine (A : LeviSpace θ) : IsAffine A.M.X.left :=
  have := A.levi.isConnectedReductive.isAffineHom
  isAffine_of_isAffineHom A.M.X.hom

attribute [local instance] leviRealAffine

/-- The real group and space heights and their simultaneous expression in
complex coordinates for use in the exponential twist. -/
structure SplitChart.RealHeight (D : SplitChart B n) where
  group : rationalPoints B.M → D.center.parameters
  space : rationalPoints B.M → D.center.parameters
  isGroup : IsSplitHeight D.center group
  left : ∀ x z, space (x * z) = group x + space z
  spectral : Height (rationalTwist B.origin.actM) n
  group_coord : ∀ x, spectral.group x = realInclusion (D.coord (group x))
  space_coord : ∀ z, spectral.space z = realInclusion (D.coord (space z))

namespace LeviEnumeration

variable {L : Type l} (M : LeviEnumeration A L) {d : L → ℕ}
  (D : ∀ i, SplitChart (M.space i) (d i))

/-- Normalize at the base, extend by projection and compare every extension
with the given ambient height. -/
def HasSpectralHeights (C : A.Center) (E : SplitCenter θ)
    (H : rationalPoints G → E.parameters) (F : rationalPoints A.M → C.parameters)
    (K : ∀ i, (D i).RealHeight) : Prop :=
  (∃ P a, IsHeightMap C E A.m P ∧ IsSplitHeight C a ∧ IsNormalizedLeviHeight A C E P a H F) ∧
  ∀ i, (∃ P, IsLeviProjection A (M.space i) C (D i).center P ∧
    ExtendsLeviHeight A (M.space i) C (D i).center P (K i).group F (K i).space) ∧
    ∀ Q, IsHeightMap (D i).center E (M.space i).m Q →
      ∀ x, Q ((K i).space x) = H (leviPoint (M.space i) x)

/-- Weyl covariance of both factors in the spectral twist. -/
def TwistsAgree (K : ∀ i, (D i).RealHeight) : Prop :=
  ∀ i j g, A.Transports A g → (M.space i).Transports (M.space j) g →
    (D i).Orthogonal (D j) ((M.space i).coset g) →
    ∀ u, (D i).Induces (D j) ((M.space i).coset g) u → ∀ t,
      (∀ x z, rationalPoints.map (M.space j).m z =
          g * rationalPoints.map (M.space i).m x * g⁻¹ →
        (K j).spectral.character (u t) z = (K i).spectral.character t x) ∧
      ∀ x z, leviPoint (M.space j) z = twistedConjugate θ g (leviPoint (M.space i) x) →
        Height.exponential (u t) ((K j).spectral.space z) =
          Height.exponential t ((K i).spectral.space x)

end LeviEnumeration

/-- Simultaneous choice of heights, uniqueness over a chosen base height
and invariance of the two twist factors for complex parameters. -/
def LeviSpectralHeightsStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ {A : LeviSpace θ} {L : Type l} (M : LeviEnumeration A L) {d : L → ℕ}
      (D : ∀ i, SplitChart (M.space i) (d i)) (C : A.Center) (E : SplitCenter θ)
      (h : rationalPoints G → E.parameters), IsSplitHeight E h → ∀ c : E.parameters,
    let H := fun x => c + h x
    (∃ F K, M.HasSpectralHeights D C E H F K) ∧
    ∀ F K, M.HasSpectralHeights D C E H F K → M.TwistsAgree D K ∧
      ∀ K', M.HasSpectralHeights D C E H F K' → K' = K

end Langlands.Endoscopy.Archimedean
