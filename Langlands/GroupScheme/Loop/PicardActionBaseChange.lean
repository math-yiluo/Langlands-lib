import Langlands.GroupScheme.Loop.PicardAction
import Langlands.GroupScheme.Loop.FrameBaseChange
import Mathlib.CategoryTheory.Subfunctor.Basic

/-! # Change of coefficients for the twisting action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor TwistBaseChange

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {θ : J ⟶ G}

namespace Framed.IntegralAction

variable {x : Framed G A} (a : IntegralAction θ x) (f : A ⟶ B)

private abbrev comparison (H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) :=
  Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
    (Over.w (discSpecMap f)) H

private theorem naturality (θ : J ⟶ G) :
    (comparison f J).inv ≫
      (baseChange (discSpecMap f).left).map ((baseChange (discSpec A).hom).map θ) =
    (baseChange (discSpec B).hom).map θ ≫ (comparison f G).inv := by
  apply (cancel_mono (comparison f G).hom).mp
  unfold comparison
  rw [Category.assoc, Descent.pullbackComparison_naturality, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem point_restrictAct {S T : Scheme.{u}} (b : T ⟶ S)
    (H : GroupScheme S) {K : GroupScheme T} (Y : Over S) [ModObj H.X Y]
    (φ : K ⟶ (baseChange b).obj H) {Z : Over T} (j : Z ⟶ K.X)
    (y : Z ⟶ (Over.pullback b).obj Y) :
    point b Y Z ((SchemeAction.restrict (H := (baseChange b).obj H)
      (TwistBaseChange.action b H Y) φ).act j y) =
    point b H.X Z (j ≫ φ.hom.hom) • point b Y Z y := by
  rw [SchemeAction.restrict_act]
  exact point_smul b H Y _ _

private theorem point_square {T U : Scheme.{u}} (b : U ⟶ T)
    {H K : GroupScheme T} {H' K' : GroupScheme U}
    (φ : H ⟶ K) (ψ : H' ⟶ K') (α : H' ⟶ (baseChange b).obj H)
    (β : K' ⟶ (baseChange b).obj K) (e : α ≫ (baseChange b).map φ = ψ ≫ β)
    {Z : Over U} (j : Z ⟶ H'.X) :
    point b K.X Z ((j ≫ ψ.hom.hom) ≫ β.hom.hom) =
      point b H.X Z (j ≫ α.hom.hom) ≫ φ.hom.hom := by
  refine Eq.trans ?_ (point_map b φ.hom.hom (j ≫ α.hom.hom))
  apply congrArg (point b K.X Z)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun m : H' ⟶ (baseChange b).obj K => j ≫ m.hom.hom) e.symm

section General

variable {T U : Scheme.{u}} (b : U ⟶ T) {H K : GroupScheme T} {H' K' : GroupScheme U}
  (eH : (baseChange b).obj H ≅ H') (eK : (baseChange b).obj K ≅ K')
  (P : FppfTorsor K) (s : SchemeAction H P.X)

private abbrev pullAction : SchemeAction H' ((P.pullback b).changeGroup eK).X :=
  letI := s
  SchemeAction.restrict (H := (baseChange b).obj H) (TwistBaseChange.action b H P.X) eH.inv

private theorem point_action {W : Over U} (h : W ⟶ H'.X) (r : W ⟶ ((P.pullback b).changeGroup eK).X) :
    point b P.X W ((pullAction b eH eK P s).act h r) =
      s.act (point b H.X W (h ≫ eH.inv.hom.hom)) (point b P.X W r) := by
  let := s
  exact point_restrictAct b H (K := H') P.X eH.inv h r

private theorem point_torsor {W : Over U} (g : W ⟶ K'.X)
    (r : W ⟶ ((P.pullback b).changeGroup eK).X) :
    point b P.X W (g • r) =
      point b K.X W (g ≫ eK.inv.hom.hom) • point b P.X W r := by
  rw [changeGroup_smul]
  exact point_smul b K P.X _ _

set_option maxHeartbeats 750000 in
private theorem commute_pull (hc : ∀ {W : Over T} (h : W ⟶ H.X) (g : W ⟶ K.X)
    (r : W ⟶ P.X), s.act h (g • r) = g • s.act h r)
    {W : Over U} (h : W ⟶ H'.X) (g : W ⟶ K'.X)
    (r : W ⟶ ((P.pullback b).changeGroup eK).X) :
    (pullAction b eH eK P s).act h (g • r) =
      g • (pullAction b eH eK P s).act h r := by
  apply (point b P.X W).injective
  rw [point_action b eH eK P s h (g • r), point_torsor b eK P g r,
    point_torsor b eK P g _, point_action b eH eK P s h r, hc]

set_option maxHeartbeats 750000 in
private theorem frame_pull (φ : H ⟶ K) (ψ : H' ⟶ K')
    (e : eH.inv ≫ (baseChange b).map φ = ψ ≫ eK.inv)
    {V : Over T} {V' : Over U} (m : V ⟶ P.X) (n : V' ⟶ ((P.pullback b).changeGroup eK).X)
    (v : (Over.map b).obj V' ⟶ V) (hn : point b P.X V' n = v ≫ m)
    (hf : ∀ {W : Over T} (j : W ⟶ H.X) (t : W ⟶ V),
      s.act j (t ≫ m) = (j ≫ φ.hom.hom)⁻¹ • (t ≫ m))
    {W : Over U} (h : W ⟶ H'.X) (t : W ⟶ V') :
    (pullAction b eH eK P s).act h (t ≫ n) = (h ≫ ψ.hom.hom)⁻¹ • (t ≫ n) := by
  have ht : point b P.X W (t ≫ n) = ((Over.map b).map t ≫ v) ≫ m := by
    rw [Category.assoc, ← hn]
    exact (Over.mapPullbackAdj b).homEquiv_naturality_left_symm t _
  apply eq_inv_smul_iff.mpr
  apply (point b P.X W).injective
  rw [point_torsor b eK P (h ≫ ψ.hom.hom) _, point_action b eH eK P s h (t ≫ n),
    point_square b φ ψ _ _ e h]
  erw [ht, hf, smul_inv_smul]

end General

set_option maxHeartbeats 4000000 in
/-- Pull back the integral action along a map of coefficient algebras. -/
def map : IntegralAction θ (x.map f) where
  action := pullAction (discSpecMap f).left (comparison f J) (comparison f G) x.P a.action
  commute := commute_pull (discSpecMap f).left (comparison f J) (comparison f G) x.P
    a.action a.commute
  frame := frame_pull (discSpecMap f).left (comparison f J) (comparison f G) x.P a.action
    ((baseChange (discSpec A).hom).map θ) ((baseChange (discSpec B).hom).map θ)
    (naturality f θ) x.frame (x.map f).frame (punctureMap f) (point_frame f x) a.frame

private def transport {S : Scheme.{u}} {H K H' K' : GroupScheme S}
    {P : FppfTorsor H} {R : FppfTorsor K} [s : ModObj H.X R.X]
    (D : TwistedTorsor P R) (i : H ≅ H') (j : K ≅ K') :
    letI : ModObj H'.X (R.changeGroup j).X := SchemeAction.restrict (H := H) s i.inv
    TwistedTorsor (P.changeGroup i) (R.changeGroup j) := by
  letI : ModObj H'.X (R.changeGroup j).X := SchemeAction.restrict (H := H) s i.inv
  refine ⟨D.Q.changeGroup j, D.q, ?_, D.isIso_pair, ?_⟩
  · intro W h p r
    rw [changeGroup_smul]
    have e : h • r = (h ≫ i.inv.hom.hom) • (show W ⟶ R.X from r) :=
      SchemeAction.restrict_act (H := H) s i.inv h r
    rw [e]
    exact D.invariant _ _ _
  · intro W g p r
    rw [changeGroup_smul, changeGroup_smul]
    exact D.equivariant _ _ _

/-- The base change of a twist, using both structure group comparisons. -/
def mapTwist (p : Framed J A) (D : a.Twist p) : (a.map f).Twist (p.map f) :=
  letI := a.action
  letI : ModObj ((baseChange (discSpecMap f).left).obj (discGroup J A)).X
      (x.P.pullback (discSpecMap f).left).X :=
    TwistBaseChange.action (discSpecMap f).left (discGroup J A) x.P.X
  transport (D.pullback (discSpecMap f).left) (comparison f J) (comparison f G)

theorem map_twist (p : Framed J A) (D : a.Twist p) :
    (a.twist p D).map f = (a.map f).twist (p.map f) (a.mapTwist f p D) := by
  let := a.action
  have h : ((a.twist p D).map f).frame =
      lift (p.map f).frame (x.map f).frame ≫ binary (discSpecMap f).left D.q := by
    apply (point (discSpecMap f).left D.Q.X (Over.mk (puncture B).left)).injective
    refine (point_frame f (a.twist p D)).trans ?_
    refine Eq.trans ?_ (point_binary _ D.q (p.map f).frame (x.map f).frame).symm
    rw [point_frame f p, point_frame f x]
    exact comp_lift_assoc _ _ _ _
  exact congrArg (fun r : _ ⟶ ((a.twist p D).map f).P.X =>
    (⟨((a.twist p D).map f).P, r⟩ : Framed G B)) h

end Framed.IntegralAction

namespace Picard

variable (ht : TwistedTorsorStatement.{u}) [IsAffineHom J.X.hom] [Flat J.X.hom]
  [IsAffineHom G.X.hom] (X : Subfunctor (grassmannian G)) (hs : ∀ C, Stable θ (X.obj C))

/-- Twisting on a stable subfunctor commutes with all coefficient changes. -/
theorem map_act (f : A ⟶ B) (p : Grassmannian J A) (z : X.toFunctor.obj A) :
    X.toFunctor.map f (act ht (hs A) p z) =
      act ht (hs B) (mapGrassmannian J f p) (X.toFunctor.map f z) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    let x : Framed G A := Quotient.out z.val
    have hz : z.val = Quotient.mk _ x := (Quotient.out_eq _).symm
    have hx : Quotient.mk _ x ∈ X.obj A := by rw [← hz]; exact z.property
    obtain ⟨a, _⟩ := hs A x hx
    obtain ⟨D⟩ := a.exists_twist ht p
    have hz' : (X.toFunctor.map f z).val = Quotient.mk _ (x.map f) :=
      congrArg (mapGrassmannian G f) hz
    apply Subtype.ext
    change mapGrassmannian G f (act ht (hs A) (Quotient.mk _ p) z).val =
      (act ht (hs B) (Quotient.mk _ (p.map f)) (X.toFunctor.map f z)).val
    rw [act_val ht (hs A) p x z hz a D, act_val ht (hs B) _ _ _ hz' (a.map f)
      (a.mapTwist f p D)]
    exact congrArg (Quotient.mk _) (a.map_twist f p D)

end Picard
end Langlands.GroupScheme.Loop
