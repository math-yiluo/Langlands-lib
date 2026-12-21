import Langlands.Endoscopy.Transfer.Matching
import Langlands.Representation.Hecke.DoubleCoset

/-! # Spherical tests on a twisted space and on an auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Spherical
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Hecke
open scoped SimultaneousTransfer.PointInstances
universe u

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  {D : Source α} {S : Stable E}

/-- Coordinates at an origin of the compact open twisted coset. -/
structure SourceLevel (D : Source α) where
  K : OpenSubgroup (rationalPoints G)
  compact : IsCompact (K : Set (rationalPoints G))
  mass : D.dg.real K = 1
  right : IsMulRightInvariant D.dg
  preserves : ∀ x, rationalPoints.mapEquiv α x ∈ K ↔ x ∈ K
  trivial : ∀ x ∈ K, D.ω x = 1

/-- The spherical Hecke algebra on the group acting on the source. -/
abbrev SourceLevel.algebra (U : SourceLevel D) := HeckeAlgebra.Corner D.dg U.K U.compact

/-- View the bi-invariant function as a test in the source chart. -/
def SourceLevel.test (U : SourceLevel D) : U.algebra →ₗ[ℂ] SchwartzBruhat (rationalPoints G) :=
  (Hecke.TestFunction.biInvariant U.K.toSubgroup U.K.toSubgroup).subtype.comp
    (HeckeAlgebra.Corner.toBiInvariant D.dg U.K U.compact).toLinearMap

/-- The right convolution by the character-twisted Hecke function. -/
def SourceLevel.RightAction (U : SourceLevel D)
    (R : U.algebra →ₗ[ℂ] SchwartzBruhat (rationalPoints G)) : Prop :=
  ∀ h y, R h y = ∫ x, (1 : U.algebra) (y * (rationalPoints.mapEquiv α x)⁻¹) *
      (((D.ω x)⁻¹ : ℂˣ).val * h x) ∂D.dg

/-- The Haar measure for the Hecke algebra upstairs is separate from the
ambient measure for integrating auxiliary orbits downstairs. -/
structure AuxiliaryLevel (S : Stable E) where
  L : OpenSubgroup (rationalPoints J)
  compact : IsCompact (L : Set (rationalPoints J))
  dj : Measure (rationalPoints J)
  [haar : dj.IsHaarMeasure]
  mass : dj.real L = 1
  right : IsMulRightInvariant dj
  preserves : ∀ y, rationalPoints.mapEquiv φ y ∈ L ↔ y ∈ L
  fixes : ∀ c, rationalPoints.mapEquiv φ (E.includeCenter c) = E.includeCenter c
  trivial : ∀ c, E.includeCenter c ∈ L → S.χ c = 1

attribute [instance] AuxiliaryLevel.haar

/-- Ordinary compactly supported bi-invariant functions upstairs. -/
abbrev AuxiliaryLevel.algebra (V : AuxiliaryLevel S) := HeckeAlgebra.Corner V.dj V.L V.compact

/-- The target unit with central character, supported on the product of the kernel and L. -/
def AuxiliaryLevel.IsUnit (V : AuxiliaryLevel S) (g : E.testSpace S.χ) : Prop :=
  (∀ y ∈ V.L, g.val y = 1) ∧ ∀ y, g.val y ≠ 0 → ∃ c, ∃ z ∈ V.L, E.includeCenter c * z = y

/-- The two actions on the chosen auxiliary unit in rational coordinates. -/
structure Actions (V : AuxiliaryLevel S) where
  unit : E.testSpace S.χ
  isUnit : V.IsUnit unit
  left : V.algebra →ₗ[ℂ] E.testSpace S.χ
  right : V.algebra →ₗ[ℂ] E.testSpace S.χ
  left_apply : ∀ h y, (left h).val y = ∫ x, h x * unit.val (x⁻¹ * y) ∂V.dj
  right_apply : ∀ h y, (right h).val y =
    ∫ x, unit.val (y * (rationalPoints.mapEquiv φ x)⁻¹) * h x ∂V.dj

end Data

/-- Compact open test identities underlying MW I.6.4, including the twisted right
source action and the left and right convolutions of the auxiliary unit. -/
def SphericalTestsStatement : Prop :=
  (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (D : Source α) (U : SourceLevel D),
    (∀ y, U.test 1 y = Set.indicator (U.K : Set (rationalPoints G)) (fun _ => (1 : ℂ)) y) ∧
    (∀ (h : U.algebra) y, U.test h y = ∫ x, h x * (1 : U.algebra) (x⁻¹ * y) ∂D.dg) ∧
    (∃! R, U.RightAction R) ∧ ∀ R, U.RightAction R → R 1 = U.test 1 ∧
      ∀ (h : U.algebra) y, R h y = ((D.ω ((rationalPoints.mapEquiv α).symm y))⁻¹ : ℂˣ).val *
        h ((rationalPoints.mapEquiv α).symm y)) ∧
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : Stable E) (V : AuxiliaryLevel S),
    (∃! g, V.IsUnit g) ∧ Nonempty (Actions V) ∧ Subsingleton (Actions V) ∧
    ∀ A : Actions V, A.left 1 = A.unit ∧ A.right 1 = A.unit ∧
      ∀ h : V.algebra, (∀ x, h (rationalPoints.mapEquiv φ x) = h x) → A.left h = A.right h

end Langlands.Endoscopy.Transfer.Spherical
