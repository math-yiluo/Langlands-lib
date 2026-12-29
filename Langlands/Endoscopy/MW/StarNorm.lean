import Langlands.Endoscopy.MW.StarCorrection
import Langlands.Endoscopy.MW.LatticeNorm
import Langlands.Endoscopy.MW.NormGalois

/-! # Galois compatibility of the norm chart from the star actions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison
universe u

attribute [local instance] SplitPinning.towerAffine

/-- The discrepancy between the star actions on the character map is
corrected by a Weyl element commuting with the pinned twist. -/
def CorrectsStar {F k : Type u} [Field F] [Field k] [Algebra F k]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : GaloisPinningData F k G) (d' : GaloisPinningData F k H)
    {α : G ≅ G} (L : LatticeNorm d.toSplitPinning d'.toSplitPinning
      ((baseChange (baseMap F k)).mapIso α)) (σ : k ≃ₐ[F] k) : Prop :=
  ∃ w : d.toSplitPinning.rootDatum.weylGroup,
    Commute L.a.indexEquiv w.val.indexEquiv ∧
    ∀ χ, w.val.weightEquiv ((d.starAction σ).val.weightEquiv (L.f χ)) =
      L.f ((d'.starAction σ).val.weightEquiv χ)

/-- The corrected star action implies the geometric Galois square. -/
def StarNormStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [CharZero k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : GaloisPinningData F k G) (d' : GaloisPinningData F k H)
    {α : G ≅ G} (L : LatticeNorm d.toSplitPinning d'.toSplitPinning
      ((baseChange (baseMap F k)).mapIso α)) (σ : k ≃ₐ[F] k),
    CorrectsStar d d' L σ → SpaceNorm.GaloisSquare L.chart σ

end Langlands.Endoscopy.MW
