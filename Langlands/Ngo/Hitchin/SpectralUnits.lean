import Langlands.Ngo.Hitchin.SpectralRank
import Langlands.Ngo.Hitchin.Picard
import Langlands.Ngo.Hitchin.UnitRestriction

/-! # The group of units of the spectral algebra in families -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.Spectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B Y : Scheme.{u}} {n : ℕ}

private lemma affine_lfp (P : Polynomial Γ(Y, ⊤)) :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))) := by
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  change (algebraMap Γ(Y, ⊤) (AdjoinRoot P)).FinitePresentation
  rw [RingHom.finitePresentation_algebraMap]
  infer_instance

instance forgetRoot_lfp (Y : Scheme.{u}) (n : ℕ) : LocallyOfFinitePresentation (forgetRoot Y n).left :=
  MorphismProperty.of_isPullback (forgetRoot_presentation Y n).isPullback (affine_lfp _)

instance incidenceMap_lfp (D : LineBundle Y) (n : ℕ) : LocallyOfFinitePresentation (incidenceMap D n).left := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FinitePresentation)
  exact Dilation.Equivariant.map_property (forgetRoot_equivariant Y n) _ _
    @LocallyOfFinitePresentation inferInstance

/-- Apply existence for finite locally free maps once over the coefficient bundle. -/
theorem exists_units (h : UnitRestrictionStatement.{u}) (D : LineBundle Y) (n : ℕ) :
    ∃ J : CommGroupScheme (coefficientBundle D (n + 1)).left,
      IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧ Nonempty (UnitRestriction (incidenceMap D n).left J) :=
  h (incidenceMap D n).left

variable (X : Over B) {S : Over B} {D : LineBundle X.left}
  (a : Parameter X (coefficientBundle D (n + 1)) S)
  {J : CommGroupScheme (coefficientBundle D (n + 1)).left}

instance π_lfp : LocallyOfFinitePresentation (π X a) :=
  MorphismProperty.of_isPullback (isPullback X a) inferInstance

/-- Pullback of the universal unit group to the curve family represents
units for the specialized spectral projection. -/
def units (E : UnitRestriction (incidenceMap D n).left J) :
    UnitRestriction (π X a) (centralizer X J a) :=
  E.baseChange (isPullback X a)

/-- A single smooth affine group on the coefficient bundle works for all parameters. -/
theorem exists_family_units (h : UnitRestrictionStatement.{u}) (X : Over B)
    (D : LineBundle X.left) (n : ℕ) :
    ∃ J : CommGroupScheme (coefficientBundle D (n + 1)).left,
      IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧ Nonempty (UnitRestriction (incidenceMap D n).left J) ∧
        ∀ {S : Over B} (a : Parameter X (coefficientBundle D (n + 1)) S),
          IsAffineHom (centralizer X J a).X.hom ∧ Smooth (centralizer X J a).X.hom ∧
          Nonempty (UnitRestriction (π X a) (centralizer X J a)) := by
  obtain ⟨J, h₁, h₂, ⟨E⟩⟩ := exists_units h D n
  refine ⟨J, h₁, h₂, ⟨E⟩, fun {S} a => ⟨?_, centralizer_smooth X J a, ⟨units X a E⟩⟩⟩
  change IsAffineHom (pullback.snd J.X.hom a.left)
  exact MorphismProperty.pullback_snd _ _ h₁

end Langlands.Ngo.Hitchin.Spectral
