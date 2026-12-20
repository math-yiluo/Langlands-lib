import Langlands.GroupScheme.Loop.FramedScalars

/-! # Picard multiplication and twisting under coefficient extension -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace Langlands.GroupScheme.Loop.DiscScalars

open FppfTorsor

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
local notation "res" => AffineWeil.restrictScalars k K
variable {S T : Scheme.{u}} (J : GroupScheme T)
  {a : Spec (CommRingCat.of (PowerSeries k)) ⟶ T}
  {d : Spec (CommRingCat.of (PowerSeries K)) ⟶ T}
  (ha : coeff k K ≫ a = d) (A : CommAlgCat.{u} (CommRingCat.of K))

section Product

variable [IsCommMonObj ((baseChange d).obj J).X] [IsCommMonObj ((baseChange a).obj J).X]
  [IsAffineHom ((baseChange d).obj J).X.hom] [IsAffineHom ((baseChange a).obj J).X.hom]

theorem equiv_mul (x y : Grassmannian (k := CommRingCat.of K) ((baseChange d).obj J) A) :
    equiv J ha A (Picard.mul twistedTorsorStatement x y) =
      Picard.mul twistedTorsorStatement (equiv J ha A x) (equiv J ha A y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  have : IsAffineHom (discGroup ((baseChange d).obj J) A).X.hom := by
    change IsAffineHom (pullback.snd ((baseChange d).obj J).X.hom (discSpec A).hom)
    exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom ((baseChange d).obj J).X.hom)
  let D := (ContractedProduct.nonempty twistedTorsorStatement x.P y.P).some
  rw [Picard.mul_mk twistedTorsorStatement x y D]
  change _ = Picard.mul _ (Quotient.mk _ (framed J ha A x)) (Quotient.mk _ (framed J ha A y))
  exact (Picard.mul_mk twistedTorsorStatement (framed J ha A x) (framed J ha A y)
    (D.changeGroup (groupIso J ha A))).symm

variable [Flat ((baseChange d).obj J).X.hom] [Flat ((baseChange a).obj J).X.hom]
  [LocallyOfFinitePresentation ((baseChange d).obj J).X.hom] [LocallyOfFinitePresentation ((baseChange a).obj J).X.hom]


/-- The framed comparison respects the contracted product law. -/
def picardIso : Picard.functorOfTwists (k := CommRingCat.of K) twistedTorsorStatement ((baseChange d).obj J) ≅ res ⋙ Picard.functorOfTwists (k := CommRingCat.of k) twistedTorsorStatement ((baseChange a).obj J) :=
  NatIso.ofComponents (fun A => MulEquiv.toCommGrpIso {
    toEquiv := equiv J ha A
    map_mul' := equiv_mul J ha A }) (by
    intro A B f
    ext p
    exact (equiv_map J ha f p).symm)

end Product

section Transport

variable {U : Scheme.{u}} {H L H' L' : GroupScheme U} (P : FppfTorsor L)
  (i : H ≅ H') (j : L ≅ L') (b : SchemeAction H P.X)

private theorem commute_change (hc : ∀ {W : Over U} (h : W ⟶ H.X) (g : W ⟶ L.X)
    (p : W ⟶ P.X), b.act h (g • p) = g • b.act h p)
    {W : Over U} (h : W ⟶ H'.X) (g : W ⟶ L'.X) (p : W ⟶ (P.changeGroup j).X) :
    (b.restrict i.inv).act h (g • p) = g • (show W ⟶ (P.changeGroup j).X from
      (b.restrict i.inv).act h p) := by
  rw [SchemeAction.restrict_act, SchemeAction.restrict_act, changeGroup_smul, changeGroup_smul]
  exact hc _ _ _

private theorem frame_change {f : H ⟶ L} {f' : H' ⟶ L'} (w : i.inv ≫ f = f' ≫ j.inv)
    {V : Over U} (m : V ⟶ P.X)
    (hf : ∀ {W : Over U} (h : W ⟶ H.X) (t : W ⟶ V),
      b.act h (t ≫ m) = (h ≫ f.hom.hom)⁻¹ • (t ≫ m))
    {W : Over U} (h : W ⟶ H'.X) (t : W ⟶ V) :
    (b.restrict i.inv).act h (t ≫ m) = (h ≫ f'.hom.hom)⁻¹ •
      (show W ⟶ (P.changeGroup j).X from t ≫ m) := by
  have e : i.inv.hom.hom ≫ f.hom.hom = f'.hom.hom ≫ j.inv.hom.hom :=
    congrArg (fun l => (Grp.forget _).map l) w
  rw [SchemeAction.restrict_act, hf, changeGroup_smul, GrpObj.inv_comp,
    Category.assoc, Category.assoc, e]

private def twist_change {R : FppfTorsor H} [z : ModObj H.X P.X]
    (D : TwistedTorsor R P) :
    letI : ModObj H'.X (P.changeGroup j).X := SchemeAction.restrict (H := H) z i.inv
    TwistedTorsor (R.changeGroup i) (P.changeGroup j) := by
  letI : ModObj H'.X (P.changeGroup j).X := SchemeAction.restrict (H := H) z i.inv
  refine ⟨D.Q.changeGroup j, D.q, ?_, D.isIso_pair, ?_⟩
  · intro W h p r
    rw [changeGroup_smul]
    have e : h • r = (h ≫ i.inv.hom.hom) • (show W ⟶ P.X from r) :=
      SchemeAction.restrict_act (H := H) z i.inv h r
    rw [e]
    exact D.invariant _ _ _
  · intro W g p r
    rw [changeGroup_smul, changeGroup_smul]
    exact D.equivariant _ _ _

end Transport

variable (G : GroupScheme S)
  {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
  {s : Spec (CommRingCat.of (PowerSeries K)) ⟶ S}
  (h : coeff k K ≫ r = s)

variable {J G} {θ : ((baseChange d).obj J) ⟶ ((baseChange s).obj G)} {φ : ((baseChange a).obj J) ⟶ ((baseChange r).obj G)}
  (w : (groupIso J ha A).inv ≫ (baseChange (discSpec A).hom).map θ =
    (baseChange (discSpec ((AffineWeil.restrictScalars k K).obj A)).hom).map φ ≫ (groupIso G h A).inv)
  {x : Framed (k := CommRingCat.of K) ((baseChange s).obj G) A}

/-- Transport a commuting integral action across a square of group isomorphisms. -/
def integral (u : Framed.IntegralAction θ x) : Framed.IntegralAction φ (framed G h A x) where
  action := SchemeAction.restrict u.action (groupIso J ha A).inv
  commute := commute_change x.P (groupIso J ha A) (groupIso G h A) u.action u.commute
  frame := frame_change x.P (groupIso J ha A) (groupIso G h A) u.action w x.frame u.frame

/-- Transport the quotient map of the twist unchanged. -/
def changeTwist (u : Framed.IntegralAction θ x) (p : Framed ((baseChange d).obj J) A)
    (D : u.Twist p) : (integral ha A h w u).Twist (framed J ha A p) :=
  letI := u.action
  twist_change x.P (groupIso J ha A) (groupIso G h A) D

end Langlands.GroupScheme.Loop.DiscScalars
