import Langlands.Endoscopy.Transfer.UnitLemma.Datum
import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Galois.Local.SeparableInertiaDefinitions
import Langlands.GroupScheme.Rational.LeviSubgroup
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Relevant twisted Levi spaces with inherited level -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer Spherical HarmonicAnalysis LocalGalois.Separable
open scoped SimultaneousTransfer.PointInstances
universe u

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {α : G ≅ G} {β : M ≅ M} {D : Source α} {T : Source β}

/-- Triviality on the rational points of the fixed center, with centrality
tested by the inner automorphism of the group scheme. -/
def FixedCenterTrivial (D : Source α) : Prop :=
  ∀ z, G.innerIso z = Iso.refl G → rationalPoints.mapEquiv α z = z → D.ω z = 1

/-- Quasi-split source split over the maximal unramified field, at a
hyperspecial level, with the fixed-center condition of LMW §2.1. -/
structure UnramifiedSource (U : SourceLevel D) extends SourceHyperspecial U where
  quasiSplit : IsQuasiSplit G
  split : Nonempty (SplitPinning ((GroupScheme.baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap F ↥(inertiaFixedField F))))).obj G))
  fixedCenter : FixedCenterTrivial D

/-- A rational parabolic pair stabilized by the twist at `x`, with the
restricted character and intersection level. The twisted chart sends
`m` to `i(m) x` in the ambient chart. -/
structure RelevantLevi (U : SourceLevel D) (W : SourceLevel T) where
  P : GroupScheme (Spec (CommRingCat.of F))
  p : P ⟶ G
  l : M ⟶ P
  parabolic : IsParabolicSubgroup p
  levi : IsRationalLeviSubgroup l
  x : rationalPoints G
  integral : x ∈ U.K
  action : P ≅ P
  stable : p ≫ (adjointAt α x).hom = action.hom ≫ p
  restricts : l ≫ action.hom = β.hom ≫ l
  character : ∀ m, T.ω m = D.ω (rationalPoints.map (l ≫ p) m)
  relevant : FixedCenterTrivial T
  level : ∀ m, m ∈ W.K ↔ rationalPoints.map (l ≫ p) m ∈ U.K

def RelevantLevi.point {U : SourceLevel D} {W : SourceLevel T} (L : RelevantLevi U W)
    (m : rationalPoints M) : rationalPoints G :=
  rationalPoints.map (L.l ≫ L.p) m * L.x

end Data

/-- Ambient inclusion, restriction of the residual bound, the level
indicator and compatibility of pointwise restrictions with right action. -/
def LeviLevelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (D : Source α) (U : SourceLevel D),
    (FixedCenterTrivial D → ∃ L : RelevantLevi U U, ∀ g, L.point g = g) ∧
    ∀ (M : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom M.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      (β : M ≅ M) (T : Source β) (W : SourceLevel T) (L : RelevantLevi U W),
      (Weighted.WaldspurgerGroupBound F G → Weighted.WaldspurgerGroupBound F M) ∧
      (∀ m, L.point m ∈ U.K ↔ m ∈ W.K) ∧
      (∀ m, U.test 1 (L.point m) = W.test 1 m) ∧
      ∀ r s, U.RightAction r → W.RightAction s →
        (∀ m, r 1 (L.point m) = s 1 m) ∧
        ∀ h k, (∀ m, U.test h (L.point m) = W.test k m) →
          ∀ m, r h (L.point m) = s k m

end Langlands.Endoscopy.Transfer.UnitLemma
