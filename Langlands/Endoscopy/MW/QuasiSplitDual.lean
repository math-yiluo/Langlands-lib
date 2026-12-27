import Langlands.Endoscopy.MW.DualComparison
import Langlands.Endoscopy.LocalDuality.PinnedCentre
import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationProof

/-! # The quasi-split form with a prescribed pinned complex dual -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom]
  {A : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom A.X.hom]

/-- A pinned comparison identifying a prescribed action with the pinned
complex dual action from the star action of a group over the base field. -/
def PinnedDualAction (p : SplitPinning A) (ρ : Gal(K/F) → p.basedRootDatumAut)
    (d : GaloisPinningData F K H) : Prop :=
  ∃ e : p.Iso (complexPin (pinningDatum d)), ∀ σ : Gal(K/F),
    (p.basedRootDatumAutLift (ρ σ)).asIso.hom ≫ e.groupIso.hom =
      e.groupIso.hom ≫ (dualPinnedAction (pinningDatum d) (pinningStar d σ)).asIso.hom

/-- Descent of a pinned complex dual with a finite Galois action, retaining
both a compatible pinning over the splitting field and the comparison
for every choice of geometric pinning data. -/
def QuasiSplitDualStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (K : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F K] [IsGalois F K]
    {A : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom A.X.hom]
    (p : SplitPinning A) (ρ : Gal(K/F) →* p.basedRootDatumAut),
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom), IsQuasiSplit H ∧
      (∃ d : GaloisPinningData F K H,
        (∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) ∧
        QuasiSplitPinnedRealization.CompatibleVectors d ∧ PinnedDualAction p ρ d) ∧
      ∀ d : GaloisPinningData F (AlgebraicClosure F) H,
        PinnedDualAction p (fun τ => ρ (τ.restrictNormal K)) d

end Langlands.Endoscopy.MW
