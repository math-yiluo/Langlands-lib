import Langlands.GroupScheme.SectionTorsorTwist
import Langlands.GroupScheme.SectionTorsorActionProof
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.GroupScheme.TorsorTwistMap
import Langlands.GroupScheme.TorsorTwistProof

/-! # The balanced product from descent for commuting actions -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

namespace BalancedAction

variable {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X] {X : Over S}
  (d : SchemeAction H X)

/-- Invert the commuting action on the second factor so that the diagonal
quotient realizes the balanced product of two left torsors. -/
@[instance_reducible] def inverseAction : SchemeAction H X :=
  schemeActionOfPointLaws (d.act (fst H.X X)⁻¹ (snd H.X X))
    (by
      intro V t
      rw [d.naturality, GrpObj.comp_inv, lift_fst, lift_snd, inv_one, d.act_one])
    (by
      intro V h k t
      simp only [d.naturality, GrpObj.comp_inv, lift_fst, lift_snd, mul_inv_rev]
      rw [mul_comm, d.act_mul])

theorem inverseAction_act {V : Over S} (h : V ⟶ H.X) (t : V ⟶ X) :
    (inverseAction d).act h t = d.act h⁻¹ t := by
  change lift h t ≫ d.act (fst H.X X)⁻¹ (snd H.X X) = _
  rw [d.naturality, GrpObj.comp_inv, lift_fst, lift_snd]

end BalancedAction

private theorem point_precomp {S : Scheme.{u}} {T Z : Over S} {V W : Over T.left}
    (x : V ⟶ W) (a : W ⟶ (Over.pullback T.hom).obj Z) :
    point T.hom Z V (x ≫ a) = (Over.map T.hom).map x ≫ point T.hom Z W a :=
  (Over.mapPullbackAdj T.hom).homEquiv_naturality_left_symm _ _

namespace BalancedAction

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  [b : ModObj G.X Z] {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
  {c : T ⟶ C} {A : QuotientObject.Fiber G Z T}

theorem parameter (ha : OverParameter χ (𝟙 Z) c A) {V : Over T.left} (t : V ⟶ A.P.X) :
    point T.hom Z V (t ≫ A.a.hom) ≫ χ = basePoint V ≫ c := by
  unfold OverParameter at ha
  rw [Category.id_comp] at ha
  rw [point_precomp, Category.assoc, ha, ← Category.assoc, map_basePoint]

theorem exists_action (hf : IsEquivariantExtension b χ ε f) (ha : OverParameter χ (𝟙 Z) c A) :
    ∃ d : SchemeAction ((baseChange c.left).obj (fibreGroup b ε)) A.P.X,
      (∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (t : V ⟶ A.P.X) (hx : point T.hom Z V (t ≫ A.a.hom) ≫ χ = basePoint V ≫ c),
        d.act h t = sectionOperator b χ ε f c (point T.hom Z V (t ≫ A.a.hom)) hx h • t) ∧
      (∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (g : V ⟶ ((baseChange T.hom).obj G).X) (t : V ⟶ A.P.X),
        d.act h (g • t) = g • d.act h t) ∧
      ∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (t : V ⟶ A.P.X), d.act h t ≫ A.a.hom = t ≫ A.a.hom := by
  let φ := point T.hom Z A.P.X A.a.hom
  have hφ : IsOrbitObject b χ (𝟙 Z) c A.P φ := by
    refine ⟨ha, ?_⟩
    intro V g t
    dsimp only [φ]
    rw [Category.comp_id, ← point_precomp, A.a.equivariant, point_smul T.hom G Z,
      point_precomp]
    rfl
  obtain ⟨d, ⟨hd, hcomm, hfixed⟩, _⟩ := sectionTorsorAction b χ ε f hf c A.P φ hφ
  refine ⟨d, ?_, hcomm, ?_⟩
  · intro V h t hx
    generalize hz : point T.hom Z V (t ≫ A.a.hom) = z at hx ⊢
    rw [point_precomp] at hz
    subst z
    exact hd h t hx
  · intro V h t
    apply (point T.hom Z V).injective
    rw [point_precomp, point_precomp]
    exact hfixed h t

end BalancedAction

open BalancedAction in
theorem sectionTorsorTwist_of_twist (twist : TwistedTorsorStatement.{u}) :
    SectionTorsorTwistStatement.{u} := by
  intro S G _ Z C T b χ ε _ _ f hf c Q A ha
  let H := (baseChange c.left).obj (fibreGroup b ε)
  obtain ⟨d, hd, hcomm, hfixed⟩ := exists_action hf ha
  let : ModObj H.X A.P.X := inverseAction d
  have he {V : Over T.left} (h : V ⟶ H.X) (t : V ⟶ A.P.X) : h • t = d.act h⁻¹ t :=
    inverseAction_act d h t
  have hi {V : Over T.left} (h : V ⟶ H.X) (t : V ⟶ A.P.X) :
      (h • t) ≫ A.a.hom = t ≫ A.a.hom := by
    rw [he]
    exact hfixed h⁻¹ t
  have : IsAffineHom ((baseChange c.left).obj (fibreGroup b ε)).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (fibreGroup b ε).X.hom c.left) inferInstance
  have : IsAffineHom ((baseChange T.hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom T.hom) inferInstance
  obtain ⟨D⟩ := twist Q A.P (by
    intro V h g t
    rw [he, he, hcomm])
  refine ⟨⟨⟨D.Q, D.descend A.a hi⟩, ?_, D.q, D.isIso_pair, ?_,
    D.equivariant, D.q_descend A.a hi⟩⟩
  · have : EffectiveEpi ((Over.map T.hom).map D.q).left := D.isTwist.effectiveEpi
    change point T.hom Z D.Q.X (D.descend A.a hi).hom ≫ 𝟙 Z ≫ χ = basePoint D.Q.X ≫ c
    apply CocycleTorsor.hom_ext_of_effectiveEpi ((Over.map T.hom).map D.q)
    rw [← Category.assoc, ← point_precomp, D.q_descend, point_precomp,
      Category.assoc, show point T.hom Z A.P.X A.a.hom ≫ 𝟙 Z ≫ χ = _ from ha,
      ← Category.assoc, map_basePoint, ← Category.assoc, map_basePoint]
  · intro V h r t hx
    have hbal := D.invariant h r (d.act h t)
    rw [he, ← d.act_mul, inv_mul_cancel, d.act_one] at hbal
    rw [← hd h t hx]
    exact hbal

theorem sectionTorsorTwist : SectionTorsorTwistStatement.{u} :=
  sectionTorsorTwist_of_twist FppfTorsor.twistedTorsorStatement

end Langlands.GroupScheme.ActionStabilizer
