import Langlands.GroupScheme.SectionTwistCoherence

/-! # Testing the action diagrams on representatives -/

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
  {A A' : QuotientObject.Fiber G Z T}

namespace SectionTorsorTwist

theorem hom_ext (D : SectionTorsorTwist χ ε f c P A) {Y : Over T.left}
    {m n : D.B.P.X ⟶ Y}
    (h : ∀ {V : Over T.left} (p : V ⟶ P.X) (t : V ⟶ A.P.X),
      lift p t ≫ D.q ≫ m = lift p t ≫ D.q ≫ n) : m = n := by
  have : EffectiveEpi (snd P.X D.B.P.X).left := by
    change EffectiveEpi (Limits.pullback.snd P.X.hom D.B.P.X.hom)
    infer_instance
  apply CocycleTorsor.hom_ext_of_effectiveEpi (snd P.X D.B.P.X)
  have := D.isIso_pair
  apply (cancel_epi (lift (fst P.X A.P.X) D.q)).mp
  rw [lift_snd_assoc, lift_snd_assoc]
  simpa only [lift_fst_snd, Category.id_comp] using h (fst _ _) (snd _ _)

theorem triple_ext [IsCommMonObj (fibreGroup b ε).X] (K : ContractedProduct P Q)
    (W : SectionTorsorTwist χ ε f c K.Q A) {Y : Over T.left} {m n : W.B.P.X ⟶ Y}
    (h : ∀ {V : Over T.left} (p : V ⟶ P.X) (q : V ⟶ Q.X) (t : V ⟶ A.P.X),
      lift (lift p q ≫ K.q) t ≫ W.q ≫ m = lift (lift p q ≫ K.q) t ≫ W.q ≫ n) : m = n := by
  apply W.hom_ext
  intro V z t
  apply K.local_lift_ext z
  intro R x p q hz
  rw [comp_lift_assoc, comp_lift_assoc, ← hz, h]

@[reassoc] theorem IsMap.apply_map {D : SectionTorsorTwist χ ε f c P A}
    {E : SectionTorsorTwist χ ε f c Q A'} {u : P ⟶ Q} {v : A ⟶ A'} {w : D.B ⟶ E.B}
    (hw : D.IsMap E u v w) {V : Over T.left} (p : V ⟶ P.X) (t : V ⟶ A.P.X) :
    lift p t ≫ D.q ≫ w.e.iso.hom = lift (p ≫ u.iso.hom) (t ≫ v.e.iso.hom) ≫ E.q := hw p t

end SectionTorsorTwist

@[reassoc] theorem IsTwistAssociator.apply_assoc {K : ContractedProduct P Q}
    {W : SectionTorsorTwist χ ε f c K.Q A} {U : SectionTorsorTwist χ ε f c Q A}
    {D : SectionTorsorTwist χ ε f c P U.B} {w : W.B ⟶ D.B}
    (hw : IsTwistAssociator K W U D w)
    {V : Over T.left} (p : V ⟶ P.X) (q : V ⟶ Q.X) (t : V ⟶ A.P.X) :
    lift (lift p q ≫ K.q) t ≫ W.q ≫ w.e.iso.hom = lift p (lift q t ≫ U.q) ≫ D.q := hw p q t

theorem sectionTwistCoherence : SectionTwistCoherenceStatement.{u} := by
  intro S G Z C T b χ ε _ f c H F Tw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I I' A A' U U' s e v l l' m hl hl' hm
    apply QuotientObject.Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    have h := hl (𝟙 _)
    rw [Category.id_comp] at h
    rw [QuotientObject.comp_e, QuotientObject.comp_e, Hom.comp_isoHom, Hom.comp_isoHom,
      h, Category.assoc, hm, hl', Category.id_comp, Category.assoc]
  · intro P Q P' Q' A A' K W U V K' W' U' V' u u' v m n r a a' hm hn hr ha ha'
    apply QuotientObject.Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    apply W.triple_ext K
    intro R p q t
    simp only [QuotientObject.comp_e, Hom.comp_isoHom, hm.apply_map_assoc,
      ha.apply_assoc_assoc, hr.apply_map, Category.assoc, ContractedProduct.lift_map,
      ha'.apply_assoc, hn.apply_map]
  · intro P I A K W U V D s l m n a hl hm hn ha
    apply QuotientObject.Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    apply D.hom_ext
    intro R p t
    rw [QuotientObject.comp_e, Hom.comp_isoHom, hm.apply_map_assoc, hn,
      K.comp_rightUnitHom, QuotientObject.id_e, Hom.id_isoHom, Hom.id_isoHom,
      Category.comp_id, Category.comp_id, ha, hl]
  · intro P Q R A K B C' D W W' U V M N L O a a' m b' d n ha ha' hm hb hd hn
    apply QuotientObject.Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    apply W.triple_ext B
    intro X z r t
    apply K.local_lift_ext z
    intro Y x p q hz
    rw [comp_lift_assoc, comp_lift_assoc, comp_lift_assoc, comp_lift_assoc, ← hz]
    simp only [QuotientObject.comp_e, Hom.comp_isoHom, Hom.id_isoHom,
      ha.apply_assoc_assoc, ha'.apply_assoc, hm.apply_map_assoc, hb.apply_assoc_assoc,
      hn.apply_map, Category.assoc, Category.comp_id, ContractedProduct.lift_associator,
      hd.apply_assoc]
    rw [QuotientObject.id_e, Hom.id_isoHom, Category.comp_id]

end Langlands.GroupScheme.ActionStabilizer
