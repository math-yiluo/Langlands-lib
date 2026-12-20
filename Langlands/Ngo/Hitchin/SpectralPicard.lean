import Langlands.Ngo.Hitchin.SpectralUnits
import Langlands.Ngo.Hitchin.UnitTorsors
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.TorsorProductMaps
import Langlands.GroupScheme.TorsorTwistProof

/-! # The Picard groupoid for the group of units of a spectral cover -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace UnitTorsorEquivalence

variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J : CommGroupScheme Y} {E : UnitRestriction p J}
  (F : UnitTorsorEquivalence E) (L : GmFrameEquivalence.{u})

/-- Take the frame torsor on the cover and restrict it to the base. -/
def lines : PicardGroupoid Z ≌ FppfTorsor J.toGrp := (L.equiv Z).trans F.equiv

/-- The ordinary Picard class of the line recovered from a torsor. -/
def toClass (P : FppfTorsor J.toGrp) : Langlands.AlgebraicGeometry.Picard.Group Z :=
  ((F.lines L).inverse.obj P).of.classOf

theorem toClass_eq_iff (P Q : FppfTorsor J.toGrp) :
    F.toClass L P = F.toClass L Q ↔ Nonempty (P ≅ Q) := by
  change L.toClass (F.equiv.inverse.obj P) = L.toClass (F.equiv.inverse.obj Q) ↔ _
  rw [L.toClass_eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨F.equiv.inverse.preimageIso e⟩,
    fun ⟨e⟩ => ⟨F.equiv.inverse.mapIso e⟩⟩

theorem toClass_restrict (P : GmTorsor Z) :
    F.toClass L (F.equiv.functor.obj P) = L.toClass P :=
  (L.toClass_eq_iff _ _).mpr ⟨(F.equiv.unitIso.app P).symm⟩

theorem toClass_lines (M : PicardGroupoid Z) :
    F.toClass L ((F.lines L).functor.obj M) = M.of.classOf :=
  (F.toClass_restrict L _).trans (L.toClass_frame M)

theorem toClass_surjective : Function.Surjective (F.toClass L) := by
  intro x
  obtain ⟨P, rfl⟩ := L.toClass_surjective Z x
  exact ⟨F.equiv.functor.obj P, F.toClass_restrict L P⟩

/-- Every choice of contracted product goes to the sum of the line classes. -/
theorem toClass_product {P Q : FppfTorsor J.toGrp} (D : ContractedProduct P Q) :
    F.toClass L D.Q = F.toClass L P + F.toClass L Q := by
  let := isAffineHom_gm Z
  obtain ⟨R⟩ := ContractedProduct.nonempty (H := (Gm Z).toGrp) twistedTorsorStatement
    (F.equiv.inverse.obj P) (F.equiv.inverse.obj Q)
  have i := D.map (F.product R) (F.equiv.counitIso.inv.app P) (F.equiv.counitIso.inv.app Q)
  exact ((F.toClass_eq_iff L _ _).mpr ⟨asIso i⟩).trans
    ((F.toClass_restrict L R.Q).trans (L.product R))

end UnitTorsorEquivalence

namespace Spectral

variable {B : Scheme.{u}} {n : ℕ} (X : Over B) {S : Over B} {D : LineBundle X.left}
  (a : Parameter X (coefficientBundle D (n + 1)) S)
  {J : CommGroupScheme (coefficientBundle D (n + 1)).left}
  {E : UnitRestriction (incidenceMap D n).left J}

/-- The comparison on a spectral curve for the universal group of units. -/
def picardEquivalence (F : UnitTorsorEquivalence (units X a E)) (L : GmFrameEquivalence.{u}) :
    PicardGroupoid (curve X a).left ≌ Picard X J a := F.lines L

/-- The same universal group and frame comparison work for every parameter. -/
theorem exists_picardEquivalence (h : UnitRestrictionStatement.{u}) (t : UnitTorsorStatement.{u})
    (l : GmFrameStatement.{u}) (X : Over B) (D : LineBundle X.left) (n : ℕ) :
    ∃ (J : CommGroupScheme (coefficientBundle D (n + 1)).left)
      (E : UnitRestriction (incidenceMap D n).left J) (L : GmFrameEquivalence.{u}),
      IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧
      ∀ {S : Over B} (a : Parameter X (coefficientBundle D (n + 1)) S),
        ∃ F : UnitTorsorEquivalence (units X a E),
          ∀ {P Q : Picard X J a} (R : ContractedProduct P Q),
            ((picardEquivalence X a F L).inverse.obj R.Q).of.classOf =
              ((picardEquivalence X a F L).inverse.obj P).of.classOf +
              ((picardEquivalence X a F L).inverse.obj Q).of.classOf := by
  obtain ⟨J, ha, hs, ⟨E⟩, hp⟩ := exists_family_units h X D n
  obtain ⟨L⟩ := l
  refine ⟨J, E, L, ha, hs, fun {S} a => ?_⟩
  obtain ⟨h₁, h₂, _⟩ := hp a
  obtain ⟨F⟩ := t (π X a) (centralizer X J a) (units X a E)
  exact ⟨F, fun {_ _} R => F.toClass_product L R⟩

end Spectral
end Langlands.Ngo.Hitchin
