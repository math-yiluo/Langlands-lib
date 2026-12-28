import Langlands.Endoscopy.Transfer.UnitLemma.Datum
import Langlands.Endoscopy.Weighted.InversionClasses

/-! # The rank one inversion twist in the unweighted transfer relation -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer Spherical
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {α : G ≅ G} {N : NormData α (Iso.refl H)} {D : Source α}
  {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}

/-- Split multiplicative coordinates with the inversion action and trivial
target. The neutral centralizers carry the mass-one measures of points. -/
structure InversionData (B : Factors N D S) (U : SourceLevel D) (V : AuxiliaryLevel S) where
  source : SourceHyperspecial U
  target : TargetHyperspecial V
  coord : rationalPoints G ≃* Fˣ
  level : ∀ x, x ∈ U.K ↔ coord x ∈ Weighted.Inversion.K F
  twist : ∀ x, coord (rationalPoints.mapEquiv α x) = (coord x)⁻¹
  character : D.ω = 1
  dim : Module.finrank F (Additive (lieKernel G F)) = 1
  differential : ∀ p, adjointDifferential α p = -LinearMap.id
  determinant : N.det = 2
  point : Subsingleton (rationalPoints H)
  zero : Subsingleton (Additive (lieKernel H F))
  regular : ∀ p, Nonempty (RegularModel α p)
  strong : ∀ δ, N.Strong δ
  related : ∀ δ p, N.Related δ p
  neutral : ∀ p, neutralPoints (D.model p).i = ⊥
  sourceMass : ∀ p, IsProbabilityMeasure (D.neutral p).dh
  targetMass : ∀ δ, IsProbabilityMeasure (S.measures δ).dh
  compatible : N.CompatibleMeasures D S
  reference : N.Pairs E
  value : B.Δ reference = 1
  ratios : ∀ y, B.relative.relative y reference = 1

/-- The rational square class of a point in inversion coordinates. -/
def InversionData.squareClass {B : Factors N D S} {U : SourceLevel D} {V : AuxiliaryLevel S}
    (I : InversionData B U V) (p : Regular α) : Weighted.Inversion.Classes F :=
  QuotientGroup.mk (I.coord p.val)

end Data

/-- The four rational classes contribute twice one half to the single
stable class in odd residue characteristic. -/
def InversionUnitStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (_ : 2 < ringChar (LocalField.ResidueField F))
    (G H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (α : G ≅ G) (N : NormData α (Iso.refl H)) (D : Source α)
    (E : Auxiliary (Iso.refl H) (Iso.refl H)) (S : Stable E)
    (B : Factors N D S) (U : SourceLevel D) (V : AuxiliaryLevel S)
    (A : Actions V) (I : InversionData B U V),
    N.twistRoot = 1 ∧
    (∀ p : Regular α, D.index p = 2 ∧ sqrtDiscriminant α p.val = 1 ∧
      sourceOrbital D p (U.test 1) =
        ((Weighted.Inversion.unitClass F).range : Set (Weighted.Inversion.Classes F)).indicator
          (fun _ => (2 : ℂ)⁻¹) (I.squareClass p)) ∧
    (∀ (δ : Regular (Iso.refl H)) (R : N.Representatives E δ)
        (T : StableRepresentatives (Iso.refl H) δ),
      R.reps.card = 4 ∧ Function.Bijective (fun p : ↥R.reps => I.squareClass p.val) ∧
      (∀ p, rawFactor B δ p = 1) ∧ IsProbabilityMeasure (S.measures δ).ν ∧
      stableOrbitalIntegral S δ T A.unit = 1 ∧
      transferSum D (rawFactor B) δ R (U.test 1) = 1) ∧
    UnitMatches B U A

end Langlands.Endoscopy.Transfer.UnitLemma
