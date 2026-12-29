import Langlands.Ngo.Hitchin.LineGroupIso
import Langlands.Ngo.Local.RestrictCentre
import Langlands.GroupScheme.IdentityComponentRationalTransport

/-! # Central sections in a line frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped HenselianComponents
open Langlands.GroupScheme.IdentityComponent Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin
open Cameral Local

section Reduction
variable {R F : Type u} [CommRing R] [Field F] [Algebra R F]

/-- An isomorphism carries a family meeting all rational components of the fibre
to another such family. -/
theorem transfer_central_sections {H J : GroupScheme (Spec (.of R))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (i : H ≅ J) {L : Type*} (sec : L → rationalPoints H)
    (hs : Function.Surjective (reductionComponent F H ∘ sec)) :
    Function.Surjective (reductionComponent F J ∘ fun ψ => sec ψ ≫ i.hom.hom.hom) := by
  let b := Spec.algebraMap R F
  let e := rationalComponentEquiv ((baseChange b).mapIso i)
  intro y
  obtain ⟨ψ, hψ⟩ := hs (e.symm y)
  refine ⟨ψ, Eq.trans ?_ ((congrArg e hψ).trans (e.apply_symm_apply y))⟩
  exact congrArg (rationalComponentProjection ((baseChange b).obj J))
    (baseChangeSectionHom_naturality b i.hom (sec ψ))
end Reduction

private theorem properties_of_iso {X : Scheme.{u}} {H J : GroupScheme X}
    [Smooth J.X.hom] [IsAffineHom J.X.hom] (i : H ≅ J) : Smooth H.X.hom ∧ IsAffineHom H.X.hom := by
  have : IsIso i.hom.hom.hom := (Grp.forget _).map_isIso i.hom
  have : IsIso i.hom.hom.hom.left := (Over.forget _).map_isIso i.hom.hom.hom
  rw [← Over.w i.hom.hom.hom]
  exact ⟨inferInstance, inferInstance⟩

variable {k : Type u} [Field k]
variable {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  {L : BasedDatum.{w,u,u}} {e : RootPairing.Equiv p.rootDatum L.datum}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* L.datum.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  (K : ToralTwist.KostantPair p e A B V W U χ ε)
  {E : Evaluation A K.centralizer}
  {R F : Type u} [CommRing R] [Field F] [IsCommMonObj K.centralizer.X]
  {P : Over S} (s : ρ.F.obj (op P))
  {d : ToralDilation k L.datum} (δ : A.Dilation d) (M : LineBundle S)
  {σ : Dilation ((Over.map A.base.bundle.hom).obj K.centralizer.X)}
  (h : GroupDilation K.centralizer (.ofGm δ.baseAction) σ)

local notation "Qd" => scalarTwist (Dilation.ofGm δ.baseAction) M
local notation "Ld" => scalarTwist σ M

section General
variable {H : CommGroupScheme A.base.bundle.left} {ev : Evaluation A H.toGrp}
  {τ : Dilation ((Over.map A.base.bundle.hom).obj H.X)}
  (g : GroupDilation H.toGrp (.ofGm δ.baseAction) τ)
  (b : Spec (.of R) ⟶ (δ.twistedBase M).left)
  (z : LineFrame M ((Over.map (δ.twistedBase M).hom).obj (Over.mk b)))
  (w : (Over.map (δ.twistedBase M).hom).obj (Over.mk b) ⟶ P)
  (l : Spec (.of R) ⟶ Spec (.of F))
local notation "Td" => scalarTwist τ M

/-- Prescribed values of one section before the line twist, on all compatible affine tests. -/
def ArcValues (ev : Evaluation A H.toGrp)
    (c : (Over.map (δ.twistedBase M).hom).obj (Over.mk b) ⟶ A.base.bundle)
    (x : Over.mk c.left ⟶ H.X) (ψ : Multiplicative (L.X ⧸ Q L) →* Fˣ) : Prop :=
  ∀ {T : Over S} [IsAffine T.left] (i : T ⟶ (Over.map (δ.twistedBase M).hom).obj (Over.mk b))
    {c' : T ⟶ A.base.bundle} (j : Over.mk c'.left ⟶ Over.mk c.left) (_ : j.left = i.left)
    (r : Frame A (.id ρ) c') (_ : r.s = ρ.F.map i.op (ρ.F.map w.op s)) (m : L.X),
    ev.eval r (j ≫ x) (.ofAdd m) = Units.map (i.left ≫ l).appTop.hom.toMonoidHom
      (Units.map (Scheme.ΓSpecIso (.of F)).inv.hom.toMonoidHom (ψ (.ofAdd ((Q L).mkQ m))))

/-- Prescribed values after the line twist, with the toral lift chosen on each test. -/
def LineValues (ev : Evaluation A H.toGrp) (x : Over.mk b ⟶ (g.group Td Qd).X)
    (ψ : Multiplicative (L.X ⧸ Q L) →* Fˣ) : Prop :=
  ∀ {T : Over (δ.twistedBase M).left} [IsAffine T.left] (i : T ⟶ Over.mk b)
    (r : RegularTorusFrame (X := Over.mk f) ⊤ (δ.twistedCover M) P T)
    (_ : r.w = i.left ≫ w.left) (m : L.X),
    framedTop (X := Over.mk f) (J := H) s δ M ev g r
      (z.restrict ((Over.map (δ.twistedBase M).hom).map i)) (i ≫ x) (.ofAdd m) =
      Units.map (i.left ≫ l).appTop.hom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso (.of F)).inv.hom.toMonoidHom (ψ (.ofAdd ((Q L).mkQ m))))

private theorem lift_outer {Y Y' P : Over S} (w : Y ⟶ P) (w' : Y' ⟶ P)
    (i : Y'.left ⟶ Y.left) (hw : w'.left = i ≫ w.left) (s : ρ.F.obj (op P)) :
    ∃ u : Y' ⟶ Y, u.left = i ∧ ρ.F.map w'.op s = ρ.F.map u.op (ρ.F.map w.op s) := by
  let u : Y' ⟶ Y := Over.homMk i (by rw [← Over.w w, ← Category.assoc, ← hw, Over.w])
  have hu : w' = u ≫ w := Over.OverMorphism.ext hw
  exact ⟨u, rfl, by rw [hu, op_comp, Functor.map_comp]; rfl⟩

set_option maxHeartbeats 500000 in
private theorem transport_values (x : Over.mk b ⟶ (g.group Td Qd).X)
    (ψ : Multiplicative (L.X ⧸ Q L) →* Fˣ)
    (he : ArcValues s δ M b w l (H := H) ev ((Qd).chart z (𝟙 _ ≫ basePoint (Over.mk b)))
      (g.coord Td Qd (Over.mk b) (𝟙 _) z x) ψ) :
    LineValues (H := H) s δ M g b z w l ev x ψ := by
  intro T _ i r hw m
  let j := RegularTorusFrame.untwistHom (X := Over.mk f) δ M i z
  let r' := RegularTorusFrame.untwistTop (X := Over.mk f) (P := P) (V := T) δ M r
    (z.restrict ((Over.map (δ.twistedBase M).hom).map i))
  obtain ⟨i', hi', hs'⟩ := lift_outer (ρ := ρ) w r'.outerPoint i.left hw s
  let r'' := RegularTorusFrame.cameralTop (X := Over.mk f) (Tw := A) s r'
  let T' := Over.mk ((Qd).chart (z.restrict ((Over.map (δ.twistedBase M).hom).map i))
    (𝟙 _ ≫ basePoint T)).left
  have hv := @he ((Over.map A.base.bundle.hom).obj T') ‹IsAffine T.left› i'
    (basePoint T') j hi'.symm r'' hs' m
  rw [hi'] at hv
  have hr := coord_restrict (X := Over.mk f) (J := H) (V := Over.mk b) (V' := T) δ M g i z x
  exact (congrArg (fun y => ev.eval r'' y (.ofAdd m))
    hr).trans hv

end General

variable [Algebra k F] [Algebra R F] [IsAlgClosed F]

set_option maxHeartbeats 900000 in
/-- Central sections of the line twist over an arc. Only the outer lift must
extend over the whole arc. The toral lift may be chosen on the test. -/
theorem lineArcCentre (hc : CentralFrameEvaluationStatement.{u,v,w,u})
    (ht : TwistedArcCentreStatement.{u,v,w}) (ha : GeometricArcCentreStatement.{u,w})
    (hg : GoodCharacteristic k p.base) (hn : K.IsCameralEvaluation E)
    (b : Spec (.of R) ⟶ (δ.twistedBase M).left)
    (z : LineFrame M ((Over.map (δ.twistedBase M).hom).obj (Over.mk b)))
    (w : (Over.map (δ.twistedBase M).hom).obj (Over.mk b) ⟶ P)
    (l : Spec (.of R) ⟶ Spec (.of F))
    (hl : (b ≫ (δ.twistedBase M).hom) ≫ f = l ≫ Spec.algebraMap k F)
    (hr : Spec.algebraMap R F ≫ l = 𝟙 _) :
    let J := (baseChange b).obj (h.group Ld Qd)
    ∀ [Smooth J.X.hom] [IsAffineHom J.X.hom],
    ∃ sec : (Multiplicative (L.X ⧸ Q L) →* Fˣ) → rationalPoints J,
      Function.Surjective (reductionComponent F J ∘ sec) ∧
      ∀ ψ, LineValues (H := { toGrp := K.centralizer }) s δ M h b z w l E
        (baseChangeBasePointsEquiv b (h.group Ld Qd) (sec ψ)) ψ := by
  intro J _ _
  let c := (Qd).chart z (𝟙 _ ≫ basePoint (Over.mk b))
  let u : J ≅ (baseChange c.left).obj K.centralizer := h.lineGroupIso Ld Qd (Over.mk b) z
  obtain ⟨_, _⟩ := properties_of_iso u.symm
  obtain ⟨sec, hs, he⟩ := eval_on_arc K hc ht ha hg hn (b ≫ (δ.twistedBase M).hom)
    (ρ.F.map w.op s) c l hl hr
  refine ⟨fun ψ => sec ψ ≫ u.inv.hom.hom, transfer_central_sections u.symm sec hs, ?_⟩
  intro ψ
  have hx : h.coord Ld Qd (Over.mk b) (𝟙 _) z
      (baseChangeBasePointsEquiv b (h.group Ld Qd) (sec ψ ≫ u.inv.hom.hom)) =
      baseChangeBasePointsEquiv c.left K.centralizer (sec ψ) := by
    refine (h.lineGroupIso_section Ld Qd (Over.mk b) z _).symm.trans ?_
    apply congrArg (baseChangeBasePointsEquiv c.left K.centralizer)
    change (sec ψ ≫ u.inv.hom.hom) ≫ u.hom.hom.hom = sec ψ
    rw [Category.assoc, ← Grp.comp_hom_hom, u.inv_hom_id]
    exact Category.comp_id _
  apply transport_values (H := { toGrp := K.centralizer }) s δ M h b z w l
  rw [hx]
  exact @he ψ

end Langlands.Ngo.Hitchin
