import Langlands.GroupScheme.SectionTwistConstraints
import Langlands.GroupScheme.SectionTorsorTwistMapProof
import Langlands.GroupScheme.TorsorTwistAssociator

/-! # The unit and associator descend with the map to the action space -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  [b : ModObj G.X Z] {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
  {c : T ⟶ C}
  {P Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
  {A : QuotientObject.Fiber G Z T}

namespace SectionTorsorTwist

theorem invariant (D : SectionTorsorTwist χ ε f c P A)
    (ha : OverParameter χ (𝟙 Z) c A) {V : Over T.left}
    (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) (r : V ⟶ P.X) (t : V ⟶ A.P.X) :
    lift (h • r) (sectionOperator b χ ε f c (point T.hom Z V (t ≫ A.a.hom))
      (BalancedAction.parameter ha t) h⁻¹ • t) ≫ D.q = lift r t ≫ D.q := by
  rw [← D.balanced h⁻¹ (h • r) t (BalancedAction.parameter ha t), inv_smul_smul]

theorem lift_descend (D : SectionTorsorTwist χ ε f c P A)
    {V : Over T.left} (r : V ⟶ P.X) (t : V ⟶ A.P.X) :
    (lift r t ≫ D.q) ≫ D.B.a.hom = t ≫ A.a.hom := by
  rw [Category.assoc, D.descend, lift_snd_assoc]

variable [IsCommMonObj (fibreGroup b ε).X]

private theorem existsUnique_unit (hf : IsEquivariantExtension b χ ε f)
    (ha : OverParameter χ (𝟙 Z) c A) (D : SectionTorsorTwist χ ε f c P A)
    (s : 𝟙_ (Over T.left) ⟶ P.X) : ∃! w : A ⟶ D.B, D.IsUnit s w := by
  obtain ⟨d, _, hi⟩ := D.presentation hf ha
  let X : TwistedTorsor P A.P := ⟨D.B.P, D.q, hi, D.isIso_pair, D.equivariant⟩
  have he {V : Over T.left} (t : V ⟶ A.P.X) :
      t ≫ (X.unitHom s).iso.hom = lift (toUnit V ≫ s) t ≫ D.q := X.comp_unitHom s t
  refine ⟨⟨X.unitHom s, ?_⟩, he, ?_⟩
  · simpa only [Category.id_comp] using
      (congrArg (fun z => z ≫ D.B.a.hom) (he (𝟙 A.P.X))).trans
        (D.lift_descend (toUnit _ ≫ s) (𝟙 _))
  · intro w hw
    apply QuotientObject.Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    simpa only [Category.id_comp] using (hw (𝟙 _)).trans (he (𝟙 _)).symm

private theorem existsUnique_associator (hf : IsEquivariantExtension b χ ε f)
    (ha : OverParameter χ (𝟙 Z) c A) (K : ContractedProduct P Q)
    (W : SectionTorsorTwist χ ε f c K.Q A) (U : SectionTorsorTwist χ ε f c Q A)
    (D : SectionTorsorTwist χ ε f c P U.B) :
    ∃! w : W.B ⟶ D.B, IsTwistAssociator K W U D w := by
  obtain ⟨d, hd, hi⟩ := U.presentation hf ha
  let H := (baseChange c.left).obj (fibreGroup b ε)
  let X : TwistedTorsor Q A.P := ⟨U.B.P, U.q, hi, U.isIso_pair, U.equivariant⟩
  let Y : TwistedTorsor K.Q A.P := ⟨W.B.P, W.q, by
    intro V h r t
    change lift (h • r) (d.act h t) ≫ W.q = _
    rw [hd, W.invariant ha], W.isIso_pair, W.equivariant⟩
  let : ModObj H.X U.B.P.X := X.residualAction
  have hj {V : Over T.left} (h : V ⟶ H.X) (p : V ⟶ P.X) (z : V ⟶ U.B.P.X) :
      lift (h • p) (h • z) ≫ D.q = lift p z ≫ D.q := by
    apply X.isTwist.local_lift_ext z
    intro R x q t hz
    rw [comp_lift_assoc, comp_lift_assoc, ModObj.comp_smul, ModObj.comp_smul, ← hz,
      X.residual_smul]
    change lift ((x ≫ h) • (x ≫ p)) (lift q (d.act (x ≫ h) t) ≫ U.q) ≫ D.q =
      lift (x ≫ p) (lift q t ≫ U.q) ≫ D.q
    have hv := congrArg (point T.hom Z R) (U.lift_descend q t)
    rw [hd, U.equivariant, ← sectionOperator_congr (f := f) hv
      (BalancedAction.parameter U.parameter _) (BalancedAction.parameter ha _),
      D.invariant U.parameter]
  let Y' : TwistedTorsor P U.B.P := ⟨D.B.P, D.q, hj, D.isIso_pair, D.equivariant⟩
  let w := TwistedTorsor.associator K Y X Y'
  have hw {V : Over T.left} (p : V ⟶ P.X) (q : V ⟶ Q.X) (t : V ⟶ A.P.X) :
      lift (lift p q ≫ K.q) t ≫ W.q ≫ w.iso.hom = lift p (lift q t ≫ U.q) ≫ D.q :=
    TwistedTorsor.lift_associator K Y X Y' p q t
  refine ⟨⟨w, ?_⟩, hw, ?_⟩
  · apply TwistedTorsor.triple_ext K Y
    intro V p q t
    change lift (lift p q ≫ K.q) t ≫ W.q ≫ w.iso.hom ≫ D.B.a.hom =
      lift (lift p q ≫ K.q) t ≫ W.q ≫ W.B.a.hom
    rw [← Category.assoc W.q, ← Category.assoc, hw, D.lift_descend, U.lift_descend,
      ← Category.assoc, W.lift_descend]
  · intro w' hw'
    apply QuotientObject.Hom.ext
    exact TwistedTorsor.associator_unique K Y X Y' w'.e hw'

end SectionTorsorTwist

theorem sectionTwistConstraints : SectionTwistConstraintsStatement.{u} := by
  intro S G Z C T b χ ε _ f hf c A ha
  exact ⟨fun D s => SectionTorsorTwist.existsUnique_unit hf ha D s,
    fun K W U D => SectionTorsorTwist.existsUnique_associator hf ha K W U D⟩

end Langlands.GroupScheme.ActionStabilizer
