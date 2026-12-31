import Langlands.Ngo.Hitchin.ResidualPoints
import Langlands.GroupScheme.TorsorExtension
import Langlands.GroupScheme.TorsorTwistProof

/-! # Families in a quotient via extension of the group of frames -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks.PointGeometry

namespace Langlands.GroupScheme.FppfTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

section
variable {S : Scheme.{u}} {H G : GroupScheme S} [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] {φ : H ⟶ G} {P : FppfTorsor H} {Q : FppfTorsor G}
  {Z : Over S} [ModObj G.X Z]

/-- An equivariant map along the change of group extends to the induced torsor. -/
theorem Along.exists_equivariant (i : Along φ P Q) (c : P.X ⟶ Z)
    (hc : ∀ {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X),
      (h • p) ≫ c = (h ≫ φ.hom.hom) • (p ≫ c)) :
    ∃ b : Q.EquivariantMap Z, i.hom ≫ b.hom = c := by
  let := Along.rightAction φ
  let a := snd P.X G.X • (fst P.X G.X ≫ c)
  have ha {T : Over S} (p : T ⟶ P.X) (g : T ⟶ G.X) : lift p g ≫ a = g • (p ≫ c) := by
    unfold a
    rw [ModObj.comp_smul, lift_snd, lift_fst_assoc]
  have hi {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) (g : T ⟶ G.X) :
      lift (h • p) (h • g) ≫ a = lift p g ≫ a := by
    rw [ha, ha, Along.smul_eq φ, hc, ← mul_smul, inv_mul_cancel_right]
  have he {T : Over S} (g : T ⟶ G.X) (p : T ⟶ P.X) (r : T ⟶ G.X) :
      lift p (g * r) ≫ a = g • (lift p r ≫ a) := by
    rw [ha, ha, mul_smul]
  obtain ⟨b, hb, _⟩ := i.twist.existsUnique_equivariant a hi he
  refine ⟨b, ?_⟩
  have hh := congrArg (lift (𝟙 P.X) (1 : P.X ⟶ G.X) ≫ ·) hb
  change lift (𝟙 P.X) (1 : P.X ⟶ G.X) ≫ i.orbit ≫ b.hom = _ at hh
  rwa [← Category.assoc, i.lift_orbit, ha, one_smul, one_smul, Category.id_comp,
    Category.id_comp] at hh

end

namespace QuotientObject
open Descent (output_left value_pull base)
open private pairIso flatPull lfpPull from Langlands.Ngo.Hitchin.ResidualPoints
attribute [local instance] TwistBaseChange.action flatPull lfpPull

variable {S : Scheme.{u}} (G : GroupScheme S) [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] (Z : Over S) [ModObj G.X Z] {X Y : Over S}

/-- A point of the torsor above a test identifies the restriction of the
quotient object with the orbit object of the value at that point. -/
def pullIsoOfPoint (A : Obj (quotient G Z) X) (f : Y ⟶ X)
    (s : ArrowDescent.Pt (base A) f) (z : Y ⟶ Z)
    (hs : s.left ≫ Descent.value A = z.left) : pull f A ≅ orbitAt G Z z := by
  refine (pairIso G Z ((orbitAtHom G Z z (pull f A)).symm
    ⟨(ArrowDescent.proj f (base A)).symm s, ?_⟩)).symm
  apply Over.OverMorphism.ext
  rw [output_left, value_pull, ← Category.assoc, ArrowDescent.lift_left, hs]

/-- A family presented with an auxiliary torsor, together with the formula
for its restrictions wherever the auxiliary torsor has a section. -/
theorem exists_inducedFamily [IsAffineHom G.X.hom] {H : GroupScheme X.left}
    [IsAffineHom H.X.hom] (φ : H ⟶ (baseChange X.hom).obj G) (P : FppfTorsor H)
    (c : P.X ⟶ (Over.pullback X.hom).obj Z)
    (hc : ∀ {W : Over X.left} (h : W ⟶ H.X) (p : W ⟶ P.X),
      (h • p) ≫ c = (h ≫ φ.hom.hom) • (p ≫ c)) :
    ∃ A : Obj (quotient G Z) X, ∀ {Y : Over S} (f : Y ⟶ X)
      (s : Over.mk f.left ⟶ P.X) (z : Y ⟶ Z),
      s.left ≫ c.left ≫ Limits.pullback.fst Z.hom X.hom = z.left →
      Nonempty (pull f A ≅ orbitAt G Z z) := by
  have : IsAffineHom ((baseChange X.hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom G.X.hom›
  obtain ⟨Q, ⟨i⟩⟩ := Along.exists_extension twistedTorsorStatement φ P
  obtain ⟨b, hb⟩ := i.exists_equivariant c hc
  let A : Fiber G Z X := ⟨Q, b⟩
  refine ⟨A, ?_⟩
  intro Y f s z hz
  refine ⟨pullIsoOfPoint G Z A f (s ≫ i.hom) z ?_⟩
  change (s.left ≫ i.hom.left) ≫ b.hom.left ≫ _ = _
  rw [Category.assoc, ← Category.assoc i.hom.left, ← Over.comp_left, hb, hz]

end QuotientObject
end Langlands.GroupScheme.FppfTorsor
