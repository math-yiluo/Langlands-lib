import Langlands.Ngo.Hitchin.DilationOfGm
import Langlands.Ngo.Hitchin.LineTwistOpen
import Langlands.Ngo.ToralTwistDilation

/-! # The cameral map and regular semisimple open twisted by a line bundle -/

noncomputable section
universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open Langlands.Ngo.Hitchin
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.ToralTwist.Dilation

variable {Θ : Type v} [Group Θ] {S : Scheme.{u}} {ρ : EtaleRightTorsor S Θ}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : Θ →* P.Aut} [Finite I] {A : ToralTwist f ρ a} {δ : ToralDilation R P}
  (E : A.Dilation δ) (D : LineBundle S)

/-- The associated toral Lie bundle. -/
abbrev twistedSpace : Over S := twistedBundle (.ofGm E.spaceAction) D

/-- The associated Chevalley bundle. -/
abbrev twistedBase : Over S := twistedBundle (.ofGm E.baseAction) D

lemma cover_equivariant : (Hitchin.Dilation.ofGm E.spaceAction).Equivariant
    (.ofGm E.baseAction) A.cover :=
  (Hitchin.Dilation.ofGm_equivariant_iff _ _ _).mpr E.equivariant

/-- The quotient morphism before pulling back by a Hitchin parameter. -/
abbrev twistedCover : E.twistedSpace D ⟶ E.twistedBase D := twistedMap E.cover_equivariant D

lemma regular_stable : (Hitchin.Dilation.ofGm E.baseAction).Stable A.regular := by
  intro Z r x
  exact E.regular ((Gm.pointsEquiv S Z).symm r) x

/-- The regular semisimple open of the twisted Chevalley bundle. -/
def twistedRegular : (E.twistedBase D).left.Opens :=
  (scalarTwist (.ofGm E.baseAction) D).twistOpen A.regular

variable {D} {Z : Over S} (e : LineFrame D Z)

lemma preimage_twistedRegular (x : Z ⟶ E.twistedBase D) :
    x.left ⁻¹ᵁ E.twistedRegular D =
      ((scalarTwist (.ofGm E.baseAction) D).chart e x).left ⁻¹ᵁ A.regular :=
  LineTwist.preimage_twistOpen _ E.regular_stable e x

lemma chartIso_twistedRegular :
    ((scalarTwist (.ofGm E.baseAction) D).chartIso e).hom.left ⁻¹ᵁ
        (pullback.fst A.base.bundle.hom Z.hom ⁻¹ᵁ A.regular) =
      pullback.fst (E.twistedBase D).hom Z.hom ⁻¹ᵁ E.twistedRegular D :=
  LineTwist.chartIso_twistOpen _ E.regular_stable e

lemma chartIso_twistedCover :
    (Over.pullback Z.hom).map (E.twistedCover D) ≫
        ((scalarTwist (.ofGm E.baseAction) D).chartIso e).hom =
      ((scalarTwist (.ofGm E.spaceAction) D).chartIso e).hom ≫
        (Over.pullback Z.hom).map A.cover :=
  Hitchin.Dilation.Equivariant.map_chartIso e E.cover_equivariant _ _

variable (s : ρ.F.obj (op Z))

/-- Coordinates in both a line frame and an outer torsor frame. -/
def baseCoords : (Z ⟶ E.twistedBase D) ≃ (Z ⟶ (Over.pullback f).obj (toralBase R P)) :=
  ((scalarTwist (.ofGm E.baseAction) D).chart e).trans (A.base.chart s).symm

/-- Toral coordinates in the same pair of frames. -/
def spaceCoords : (Z ⟶ E.twistedSpace D) ≃ (Z ⟶ (Over.pullback f).obj (toralSpace R X)) :=
  ((scalarTwist (.ofGm E.spaceAction) D).chart e).trans (A.space.chart s).symm

lemma baseCoords_cover (x : Z ⟶ E.twistedSpace D) :
    E.baseCoords e s (x ≫ E.twistedCover D) =
      E.spaceCoords e s x ≫ (Over.pullback f).map (toralCover R P) := by
  apply (A.base.chart s).injective
  rw [baseCoords, spaceCoords, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply, ← A.cover_chart, Equiv.apply_symm_apply]
  exact Hitchin.Dilation.Equivariant.map_chart E.cover_equivariant _ _ e x

lemma preimage_twistedRegular_coords (x : Z ⟶ E.twistedBase D) :
    x.left ⁻¹ᵁ E.twistedRegular D =
      ((E.baseCoords e s x).left ≫ pullback.fst _ _) ⁻¹ᵁ toralRegular R P := by
  rw [E.preimage_twistedRegular e x, ← A.regular_chart s, baseCoords, Equiv.trans_apply,
    Equiv.apply_symm_apply]

/-- Trivialization of the twisted Chevalley bundle after both choices of frame. -/
def baseIso : (Over.pullback Z.hom).obj (E.twistedBase D) ≅
    (Over.pullback (Z.hom ≫ f)).obj (toralBase R P) :=
  (scalarTwist (.ofGm E.baseAction) D).chartIso e ≪≫ (A.base.chartIso s).symm ≪≫
    ((Over.pullbackComp Z.hom f).app _).symm

/-- Trivialization of the toral Lie bundle after both choices of frame. -/
def spaceIso : (Over.pullback Z.hom).obj (E.twistedSpace D) ≅
    (Over.pullback (Z.hom ≫ f)).obj (toralSpace R X) :=
  (scalarTwist (.ofGm E.spaceAction) D).chartIso e ≪≫ (A.space.chartIso s).symm ≪≫
    ((Over.pullbackComp Z.hom f).app _).symm

lemma baseIso_cover :
    (Over.pullback Z.hom).map (E.twistedCover D) ≫ (E.baseIso e s).hom =
      (E.spaceIso e s).hom ≫ (Over.pullback (Z.hom ≫ f)).map (toralCover R P) := by
  have h := TwistedSpace.IsTwistOf.square s A.cover_chart
  have hinv : (Over.pullback Z.hom).map A.cover ≫ (A.base.chartIso s).inv =
      (A.space.chartIso s).inv ≫ (Over.pullback Z.hom).map
        ((Over.pullback f).map (toralCover R P)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h' := (Over.pullbackComp Z.hom f).inv.naturality (toralCover R P)
  simp only [Functor.comp_map] at h'
  simp only [baseIso, spaceIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv]
  rw [← Category.assoc, E.chartIso_twistedCover, Category.assoc,
    ← Category.assoc ((Over.pullback Z.hom).map A.cover), hinv, Category.assoc, h',
    Category.assoc, Category.assoc]

end Langlands.Ngo.ToralTwist.Dilation
