import Langlands.Ngo.Endoscopy.GroupTwist
import Langlands.Ngo.Endoscopy.Pinned
import Langlands.GroupScheme.RelativeLevi.Borel
import Langlands.AbelianScheme.Tate.BaseChangeCoherence

/-! Forms by pinned automorphisms over schemes over a field. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard GroupScheme

universe u v

variable {X X' : Scheme.{u}}

namespace TwistedGroup

variable {D : Type v} [Group D] {ρ : EtaleRightTorsor X D}
  {Y Z : GroupScheme X} {a : D →* Aut Y} (B : TwistedGroup ρ a)

/-- Transport the source group of the charts through an equivariant isomorphism. -/
def reindex (b : D →* Aut Z) (i : Z ≅ Y)
    (hi : ∀ d, (b d).asIso.hom ≫ i.hom = i.hom ≫ (a d).asIso.hom) :
    TwistedGroup ρ b where
  bundle := B.bundle
  chart {T} e :=
    let t : (T ⟶ Z.X) ≃* (T ⟶ Y.X) :=
      { (Iso.homCongr (Iso.refl T) ((Grp.forget (Over X)).mapIso i)) with
        map_mul' := fun x y => by
          change 𝟙 T ≫ (x * y) ≫ i.hom.hom.hom =
            (𝟙 T ≫ x ≫ i.hom.hom.hom) * (𝟙 T ≫ y ≫ i.hom.hom.hom)
          rw [Category.id_comp, Category.id_comp, Category.id_comp, MonObj.mul_comp] }
    t.trans (B.chart e)
  naturality {S T} f e x := by
    change B.chart _ (𝟙 S ≫ (f ≫ x) ≫ i.hom.hom.hom) =
      f ≫ B.chart e (𝟙 T ≫ x ≫ i.hom.hom.hom)
    rw [Category.id_comp, Category.id_comp, Category.assoc, B.naturality]
  changeFrame {T} e d x := by
    change B.chart _ (𝟙 T ≫ x ≫ i.hom.hom.hom) =
      B.chart e (𝟙 T ≫ (x ≫ (b d).asIso.hom.hom.hom) ≫ i.hom.hom.hom)
    rw [Category.id_comp, Category.id_comp, B.changeFrame, Category.assoc, Category.assoc]
    exact congrArg (fun m : Z ⟶ Y => B.chart e (x ≫ m.hom.hom)) (hi d).symm

end TwistedGroup

variable {k : Type u} [Field k] (D : BasedDatum.{u,u,u}) (f : X ⟶ Spec (.of k))

/-- The pinned action after scalar extension from the ground field to `X`. -/
def relativePinnedAction : basedAutomorphisms D.datum D.base →*
    Aut ((GroupScheme.baseChange f).obj (splitGroup D k)) :=
  ((GroupScheme.baseChange f).mapAut (splitGroup D k)).comp (splitOuterAction D k)

/-- The twist of the split group by a torsor of based automorphisms. -/
abbrev PinnedForm (ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)) :=
  TwistedGroup ρ (relativePinnedAction D f)

namespace PinnedForm

variable {D f} {ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)}

/-- The same pinned local model over a new base, via the composition isomorphism. -/
def pullback (B : PinnedForm D f ρ) (g : X' ⟶ X) : PinnedForm D (g ≫ f) (ρ.pullback g) :=
  (TwistedGroup.pullback B g).reindex (relativePinnedAction D (g ≫ f))
    (baseChangeCompIso f g (splitGroup D k)) (fun d =>
      ((Functor.mapGrpNatIso (Over.pullbackComp g f)) ≪≫ Functor.mapGrpCompIso).hom.naturality
        (splitOuterAction D k d).asIso.hom)

@[simp] theorem pullback_bundle (B : PinnedForm D f ρ) (g : X' ⟶ X) :
    (pullback B g).bundle = (GroupScheme.baseChange g).obj B.bundle := rfl

theorem exists_of_descent (A : AffineTwistStatement.{u,u}) (M : TwistMapStatement.{u,u})
    (H : GroupTwistStatement.{u,u}) (D : BasedDatum.{u,u,u}) (f : X ⟶ Spec (.of k))
    (ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)) :
    ∃ B : PinnedForm D f ρ, IsAffineHom B.bundle.X.hom := by
  let : IsAffineHom ((GroupScheme.baseChange f).obj (splitGroup D k)).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (splitGroup D k).X.hom f)
      (splitPinning D k).isConnectedReductive.isAffineHom
  exact TwistedGroup.exists_of_descent A M H ρ (relativePinnedAction D f)

end PinnedForm

/-- A twist by pinned automorphisms admits a relative Borel and is reductive. -/
def PinnedFormStatement : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (D : BasedDatum.{u,u,u}) (f : X ⟶ Spec (.of k))
    (ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)) (B : PinnedForm D f ρ),
    IsRelativeQuasiSplit B.bundle

theorem PinnedForm.exists_quasiSplit (A : AffineTwistStatement.{u,u}) (M : TwistMapStatement.{u,u})
    (H : GroupTwistStatement.{u,u}) (P : PinnedFormStatement.{u})
    (ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)) :
    ∃ B : PinnedForm D f ρ, IsRelativeQuasiSplit B.bundle := by
  obtain ⟨B,_⟩ := PinnedForm.exists_of_descent A M H D f ρ
  exact ⟨B,P D f ρ B⟩

end Langlands.Ngo
