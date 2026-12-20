import Langlands.Ngo.CameralDilation
import Langlands.GroupScheme.Torus.RelativeDiagonalizableRigidity
import Langlands.GroupScheme.Torus.RelativeGeometry

/-! # Dilation acts trivially in regular cameral coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.Ngo.Hitchin
open Langlands.GroupScheme.DiagonalizableRigidity
open Langlands.GroupScheme.RelativeDiagonalizableRigidity
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
namespace Cameral.Scalar

private abbrev Points (X : Type u) [AddCommGroup X] (Z : Scheme.{u}) :=
  Multiplicative X →* Γ(Z, ⊤)ˣ

/-- A natural family of endomorphisms of the diagonalizable group with character
group `X`, indexed by units, has the same value at every scalar as at one. -/
private theorem rigid {S : Scheme.{u}} {X : Type u} [AddCommGroup X]
    (F : ∀ (V : Over S), Γ(V.left, ⊤)ˣ → (Points X V.left →* Points X V.left))
    (hnat : ∀ {V W : Over S} (a : W ⟶ V) (r : Γ(V.left, ⊤)ˣ) (χ : Points X V.left),
      F W (Units.map a.left.appTop.hom.toMonoidHom r) (resChar a.left χ) =
        resChar a.left (F V r χ))
    (V : Over S) (r : Γ(V.left, ⊤)ˣ) (χ : Points X V.left) : F V r χ = F V 1 χ := by
  let G := (Gm S).X
  let D := (diagonalizable S X).X
  let Ψ (U : Over S) (x : U ⟶ G) (t : U ⟶ D) : U ⟶ D :=
    (pointsEquiv S X U).symm (F U (Gm.pointsEquiv S U x) (pointsEquiv S X U t))
  have hm (U : Over S) (x : U ⟶ G) (t t' : U ⟶ D) :
      Ψ U x (t * t') = Ψ U x t * Ψ U x t' := by
    simp only [Ψ, map_mul]
  have hn {U U' : Over S} (a : U' ⟶ U) (x : U ⟶ G) (t : U ⟶ D) :
      Ψ U' (a ≫ x) (a ≫ t) = a ≫ Ψ U x t := by
    apply (pointsEquiv S X U').injective
    simp only [Ψ, pointsEquiv_comp, Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply, hnat]
  have : GeometricallyConnected G.hom :=
    (RelativeTorus.IsTorus.of_isSplitTorus (isSplitTorus_gm (S := S))).geometricallyConnected
  have h := eq_of_preconnected_fibres Ψ hm hn
    (fun s => (G.hom.isConnected_preimage_singleton s).isPreconnected)
    ((Gm.pointsEquiv S V).symm r) 1 ((pointsEquiv S X V).symm χ)
  simpa only [Ψ, MulEquiv.apply_symm_apply, map_one, EmbeddingLike.apply_eq_iff_eq] using h

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {J : GroupScheme A.base.bundle.left} (u : Evaluation A J)
  {d : ToralDilation k P} (E : A.Dilation d)
  {σ : Dilation ((Over.map A.base.bundle.hom).obj J.X)}
  (h : GroupDilation J (.ofGm E.baseAction) σ)
  {T U : Over S} {c : T ⟶ A.base.bundle} {b : U ⟶ A.base.bundle}
  (p : Frame A (.id ρ) c) (r : Γ(T.left, ⊤)ˣ)

private def scale : Frame A (.id ρ) ((Dilation.ofGm E.baseAction).act r c) :=
  Frame.ofLift p.s ⟨(Dilation.ofGm E.spaceAction).act r p.lift, by
    rw [Dilation.ofGm_act, E.equivariant, p.lift_cover]
    rfl⟩

private theorem scale_lift :
    (scale E p r).lift = (Dilation.ofGm E.spaceAction).act r p.lift :=
  Frame.ofLift_lift _ _

/-- Dilate the point by the fibre homomorphism and evaluate in the scaled frame. -/
private def shift : (Over.mk c.left ⟶ J.X) →* Points X T.left :=
  (u.eval (scale E p r)).comp (h.onFiber r c).choose

private theorem shift_eq {c' : T ⟶ A.base.bundle} (p' : Frame A (.id ρ) c')
    (y : Over.mk c.left ⟶ J.X) (y' : Over.mk c'.left ⟶ J.X)
    (hl : p'.lift = (Dilation.ofGm E.spaceAction).act r p.lift)
    (hs : p'.s = p.s)
    (hy : y'.left = (σ.act r (totalPoint (J := J) c y)).left) :
    shift u E h p r y = u.eval p' y' := by
  have hc : c' = (Dilation.ofGm E.baseAction).act r c := by
    rw [← p'.lift_cover, hl, Dilation.ofGm_act, E.equivariant, p.lift_cover]
    rfl
  subst c'
  have hp : p' = scale E p r := Frame.ext_lift hs (hl.trans (scale_lift E p r).symm)
  have he : y' = (h.onFiber r c).choose y := by
    apply Over.OverMorphism.ext
    exact hy.trans ((h.onFiber r c).choose_spec y)
  rw [hp, he]
  rfl

private theorem eval_nat (g : U ⟶ T) (hg : g ≫ c = b) (y : Over.mk c.left ⟶ J.X) :
    u.eval (p.restrict g hg) (overParameter g hg ≫ y) = resChar g.left (u.eval p y) := by
  apply MonoidHom.ext
  intro x
  exact u.naturality g hg p y x.toAdd

private theorem shift_nat (g : U ⟶ T) (hg : g ≫ c = b) (y : Over.mk c.left ⟶ J.X) :
    shift u E h (p.restrict g hg) (Units.map g.left.appTop.hom.toMonoidHom r)
      (overParameter g hg ≫ y) = resChar g.left (shift u E h p r y) := by
  let q := scale E p r
  let z := (h.onFiber r c).choose y
  change _ = resChar g.left (u.eval q z)
  rw [← eval_nat u q g rfl z]
  apply shift_eq
  · rw [Frame.restrict_lift, Frame.restrict_lift, scale_lift, Dilation.naturality]
  · rfl
  · have e : totalPoint (J := J) b (overParameter g hg ≫ y) =
        g ≫ totalPoint (J := J) c y := rfl
    rw [e, ← σ.naturality]
    change g.left ≫ z.left = g.left ≫ (σ.act r (totalPoint (J := J) c y)).left
    rw [(h.onFiber r c).choose_spec y]

variable (hu : u.Regular) (hc : c.left ⁻¹ᵁ A.regular = ⊤)

/-- Invert the original regular chart to express `shift` in character coordinates. -/
private def coord : Points X T.left →* Points X T.left :=
  (shift u E h p r).comp (MulEquiv.ofBijective (u.eval p) (hu.1 T c hc p)).symm.toMonoidHom

private theorem coord_apply (y : Over.mk c.left ⟶ J.X) :
    coord u E h p r hu hc (u.eval p y) = shift u E h p r y := by
  let e := MulEquiv.ofBijective (u.eval p) (hu.1 T c hc p)
  change shift u E h p r (e.symm (e y)) = _
  rw [MulEquiv.symm_apply_apply]

private theorem coord_nat (g : U ⟶ T) (hg : g ≫ c = b)
    (hb : b.left ⁻¹ᵁ A.regular = ⊤) (χ : Points X T.left) :
    coord u E h (p.restrict g hg) (Units.map g.left.appTop.hom.toMonoidHom r) hu hb
      (resChar g.left χ) = resChar g.left (coord u E h p r hu hc χ) := by
  obtain ⟨y, rfl⟩ := (hu.1 T c hc p).2 χ
  rw [← eval_nat u p g hg y, coord_apply, coord_apply, shift_nat]

/-- Apply rigidity over the test scheme, pulling the fixed frame back to every test over it. -/
private theorem constant (χ : Points X T.left) :
    coord u E h p r hu hc χ = coord u E h p 1 hu hc χ := by
  let F (V : Over T.left) (s : Γ(V.left, ⊤)ˣ) : Points X V.left →* Points X V.left :=
    coord u E h (p.restrict (basePoint V) rfl) s hu (A.regular_comp hc (basePoint V))
  have hn {V W : Over T.left} (g : W ⟶ V) (s : Γ(V.left, ⊤)ˣ) (x : Points X V.left) :
      F W (Units.map g.left.appTop.hom.toMonoidHom s) (resChar g.left x) =
        resChar g.left (F V s x) := by
    let l := (Over.map T.hom).map g
    have hl : l ≫ basePoint V = basePoint W := map_basePoint g
    have hb : l ≫ basePoint V ≫ c = basePoint W ≫ c := by rw [← Category.assoc, hl]
    have hp : (p.restrict (basePoint V) rfl).restrict l hb = p.restrict (basePoint W) rfl := by
      apply Frame.ext_lift
      · change ρ.F.map l.op (ρ.F.map (basePoint V).op p.s) = ρ.F.map (basePoint W).op p.s
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hl]
      · rw [Frame.restrict_lift, Frame.restrict_lift, Frame.restrict_lift, ← Category.assoc, hl]
    have e := coord_nat u E h (p.restrict (basePoint V) rfl) s hu
      (A.regular_comp hc (basePoint V)) l hb (A.regular_comp hc (basePoint W)) x
    rw [hp] at e
    exact e
  let V : Over T.left := Over.mk (𝟙 T.left)
  let g : (Over.map T.hom).obj V ⟶ T := basePoint V
  have en (s : Γ(T.left, ⊤)ˣ) : F V s χ = coord u E h p s hu hc χ := by
    have e := coord_nat u E h p s hu hc g rfl (A.regular_comp hc g) χ
    have he : Units.map g.left.appTop.hom.toMonoidHom = MonoidHom.id _ := by
      ext t
      change ((𝟙 T.left : T.left ⟶ T.left).appTop.hom t.val) = t.val
      simp
    unfold resChar at e
    rw [he] at e
    exact e
  exact (en r).symm.trans ((rigid F hn V r χ).trans (en 1))

end Cameral.Scalar

open Cameral.Scalar in
/-- The regular chart is unchanged by simultaneous dilation of both points. -/
theorem cameralDilation : CameralDilationStatement.{u,v,w,z} := by
  intro k _ I _ X Y _ _ P S f D _ ρ a A J u hu d E σ h T c hc p r p' y y' hl hs hy
  have e := constant u E h p r hu hc (u.eval p y)
  rw [coord_apply, coord_apply, shift_eq u E h p r p' y y' hl hs hy] at e
  refine e.trans (shift_eq u E h p 1 p y y ?_ rfl ?_)
  · rw [Dilation.act_one]
  · rw [Dilation.act_one]
    rfl

end Langlands.Ngo
