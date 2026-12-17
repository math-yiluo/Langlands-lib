import Langlands.Ngo.CameralRegularEvaluation
import Langlands.Ngo.CameralFrames
import Langlands.Ngo.CameralLocalLifts
import Langlands.Ngo.CameralTorusDescent
import Langlands.Ngo.Endoscopy.Forms
import Langlands.Ngo.ToralInertia
import Langlands.Ngo.ToralTwistWeylProof
import Langlands.Ngo.ToralTwistTorsorProof

/-! # Regular cameral evaluation and the associated torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo.ToralTwist
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut} {A : ToralTwist f ρ a} {W : A.Weyl}
  {T U V : Over S} {c : T ⟶ A.base.bundle}

attribute [local instance] finite_weylGroup

open ConstantFinite in
/-- The difference of two frames above a regular parameter, characterized
by its constant restrictions. -/
theorem Frame.localMove (hW : W.SimplyTransitive) (hc : c.left ⁻¹ᵁ A.regular = ⊤)
    (p p' : Frame A (.id ρ) c) :
    ∃ d : LocallyConstant T.left (P.weylGroup ⋊[weylAction a] D),
      ∀ {U : Over S} (g : U ⟶ T) {b : U ⟶ A.base.bundle} (hg : g ≫ c = b) q,
        d.comap g.left.base.hom = LocallyConstant.const U.left q ↔
          (p.restrict g hg).move q = p'.restrict g hg := by
  obtain ⟨l, hl, _⟩ := ρ.simply_transitive p.s p'.s
  let w := Weyl.division hW hc ⟨p.lift, p.lift_cover⟩ ⟨p'.lift, p'.lift_cover⟩
  have hw : W.action.act w p.lift = p'.lift := Weyl.division_act hW hc _ _
  let v := labels ((W.chart p.s).symm w)
  have hv : W.chart p.s (sectionOf v) = w := by
    unfold v
    rw [sectionOf_labels, MulEquiv.apply_symm_apply]
  let d : LocallyConstant T.left (P.weylGroup ⋊[weylAction a] D) :=
    ⟨fun t => ⟨(v t)⁻¹, l t⟩,
      v.isLocallyConstant.comp₂ l.isLocallyConstant (fun x y => (⟨x⁻¹, y⟩ : _ ⋊[weylAction a] D))⟩
  refine ⟨d, ?_⟩
  intro U g b hg q
  have hs : ρ.act (p.restrict g hg).s (l.comap g.left.base.hom) = (p'.restrict g hg).s := by
    change ρ.act (ρ.F.map g.op p.s) _ = ρ.F.map g.op p'.s
    rw [← ρ.restrict_act, hl]
  have hx : W.action.act (W.chart (p.restrict g hg).s (sectionOf (v.comap g.left.base.hom)))
      (p.restrict g hg).lift = (p'.restrict g hg).lift := by
    rw [Frame.restrict_lift, Frame.restrict_lift, ← comp_sectionOf]
    change W.action.act (W.chart (ρ.F.map g.op p.s) _) _ = _
    rw [← W.naturality, hv, ← SchemeAction.naturality, hw]
  constructor
  · intro h
    have hr : l.comap g.left.base.hom = LocallyConstant.const U.left q.right :=
      LocallyConstant.ext fun t => congrArg SemidirectProduct.right (DFunLike.congr_fun h t)
    have hl' : v.comap g.left.base.hom = LocallyConstant.const U.left q.left⁻¹ := by
      refine LocallyConstant.ext fun t => ?_
      have ht : (v (g.left t))⁻¹ = q.left :=
        congrArg SemidirectProduct.left (DFunLike.congr_fun h t)
      exact inv_eq_iff_eq_inv.mp ht
    rw [hr] at hs
    rw [hl', sectionOf_const] at hx
    apply Frame.ext_lift hs
    rw [Frame.move_lift _ W]
    exact hx
  · intro h
    have hr := (ρ.simply_transitive (p.restrict g hg).s (p'.restrict g hg).s).unique hs
      (show ρ.act _ (LocallyConstant.const U.left q.right) = _ from congrArg Frame.s h)
    have hq := congrArg Frame.lift h
    rw [Frame.move_lift _ W] at hq
    have reg : ((p.restrict g hg).lift ≫ A.cover).left ⁻¹ᵁ A.regular = ⊤ := by
      rw [Frame.lift_cover, ← hg]
      exact A.regular_comp hc g
    have he := (hW (p.restrict g hg).lift (p'.restrict g hg).lift reg
      (by rw [Frame.lift_cover, Frame.lift_cover])).unique hx hq
    have hl' : v.comap g.left.base.hom = LocallyConstant.const U.left q.left⁻¹ := by
      apply sectionOf_injective (S := S) (T := U)
      rw [sectionOf_const]
      exact (W.chart (p.restrict g hg).s).injective he
    refine LocallyConstant.ext fun t => SemidirectProduct.ext ?_ (DFunLike.congr_fun hr t)
    exact inv_eq_iff_eq_inv.mpr (DFunLike.congr_fun hl' t)

private theorem restrict_twice (p : Frame A (.id ρ) c) {b : U ⟶ A.base.bundle}
    {b' : V ⟶ A.base.bundle} (g : U ⟶ T) (hg : g ≫ c = b) (h : V ⟶ U)
    (hh : h ≫ b = b') (he : (h ≫ g) ≫ c = b') :
    (p.restrict g hg).restrict h hh = p.restrict (h ≫ g) he := by
  apply Frame.ext
  · change ρ.F.map h.op (ρ.F.map g.op p.s) = ρ.F.map (h ≫ g).op p.s
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  · exact (Category.assoc _ _ _).symm

private theorem root_vacuous (hW : W.SimplyTransitive) (hc : c.left ⁻¹ᵁ A.regular = ⊤)
    (y : families A (.id ρ) c) : y ∈ rootFamilies A (.id ρ) c := by
  intro L _ _ r g p i hi
  obtain ⟨d, hd⟩ := Frame.localMove hW (A.regular_comp hc g) p p
  let q : P.weylGroup ⋊[weylAction a] D := ⟨RootPairing.weylGroup.ofIdx P i, 1⟩
  have hq : p.move q = p := by
    apply Frame.ext_lift
    · exact ρ.act_one p.s
    · rw [Frame.move, Frame.change_lift]
      exact congrArg Frame.lift hi
  have eq := (hd (𝟙 _) rfl q).mpr (by rw [← Frame.restrict_move, hq])
  have eq' := (hd (𝟙 _) rfl 1).mpr (Frame.move_one _)
  have h1 : q = 1 := DFunLike.congr_fun (eq.symm.trans eq')
    (⊥ : PrimeSpectrum L)
  exact (ToralWeyl.reflection_ne P i (congrArg SemidirectProduct.left h1)).elim

namespace Extension

/-- Pullback on torus points for the change of coordinates on weights. -/
private def translate (a : D →* P.Aut) (q : P.weylGroup ⋊[weylAction a] D) :
    (diagonalizable S X).X ⟶ (diagonalizable S X).X :=
  (diagonalizableMap S (weylLift a q).weightEquiv.toAddEquiv.toAddMonoidHom).hom.hom

omit [Finite I] in
private theorem translate_eval (q : P.weylGroup ⋊[weylAction a] D)
    (y : T ⟶ (diagonalizable S X).X) (χ : X) :
    pointsEquiv S X T (y ≫ translate a q) (.ofAdd χ) =
      pointsEquiv S X T y (.ofAdd ((weylLift a q).weightEquiv χ)) := by
  rw [translate, pointsEquiv_diagonalizableMap]
  rfl

omit [Finite I] in
private theorem translate_mul (q r : P.weylGroup ⋊[weylAction a] D) :
    translate (S := S) a (q * r) = translate a q ≫ translate a r := by
  apply (pointsEquiv S X _).injective
  apply MonoidHom.ext
  intro l
  rw [show l = Multiplicative.ofAdd l.toAdd from rfl, translate_eval]
  have he (m : X) (s : P.weylGroup ⋊[weylAction a] D) :
      pointsEquiv S X _ (translate (S := S) a s) (.ofAdd m) =
        pointsEquiv S X _ (𝟙 (diagonalizable S X).X) (.ofAdd ((weylLift a s).weightEquiv m)) := by
    simpa only [Category.id_comp] using translate_eval s (𝟙 (diagonalizable S X).X) m
  rw [he, he, map_mul]
  rfl

variable (hW : W.SimplyTransitive) (hc : c.left ⁻¹ᵁ A.regular = ⊤)

/-- Extend a split point from one frame to another by gluing on the fibres
of the difference label. -/
private def value (p p' : Frame A (.id ρ) c) (y : T ⟶ (diagonalizable S X).X) :
    T ⟶ (diagonalizable S X).X :=
  ConstantFinite.glue (Frame.localMove hW hc p p').choose (fun q => y ≫ translate a q)

private theorem value_spec (p p' : Frame A (.id ρ) c) (y : T ⟶ (diagonalizable S X).X)
    (g : U ⟶ T) {b : U ⟶ A.base.bundle} (hg : g ≫ c = b) (q : P.weylGroup ⋊[weylAction a] D)
    (h : (p.restrict g hg).move q = p'.restrict g hg) :
    g ≫ value hW hc p p' y = g ≫ y ≫ translate a q :=
  ConstantFinite.comp_glue_of_eq _ _ g q (((Frame.localMove hW hc p p').choose_spec g hg q).mpr h)

private theorem value_natural (p p' : Frame A (.id ρ) c) (y : T ⟶ (diagonalizable S X).X)
    (g : U ⟶ T) {b : U ⟶ A.base.bundle} (hg : g ≫ c = b)
    (hb : b.left ⁻¹ᵁ A.regular = ⊤) :
    value hW hb (p.restrict g hg) (p'.restrict g hg) (g ≫ y) = g ≫ value hW hc p p' y := by
  obtain ⟨d, hd⟩ := Frame.localMove hW hb (p.restrict g hg) (p'.restrict g hg)
  apply ConstantFinite.hom_ext_of_const d
  intro V f q h
  have he := (hd f rfl q).mp h
  rw [value_spec _ _ _ _ _ f rfl q he, ← Category.assoc f g, Category.assoc g y]
  have hf : (f ≫ g) ≫ c = f ≫ b := by rw [Category.assoc, hg]
  rw [restrict_twice p g hg f rfl hf, restrict_twice p' g hg f rfl hf] at he
  rw [value_spec _ _ _ _ _ _ hf q he, Category.assoc]

private theorem value_move (p p' : Frame A (.id ρ) c) (y : T ⟶ (diagonalizable S X).X)
    (q : P.weylGroup ⋊[weylAction a] D) :
    value hW hc p (p'.move q) y = value hW hc p p' y ≫ translate a q := by
  obtain ⟨d, hd⟩ := Frame.localMove hW hc p p'
  apply ConstantFinite.hom_ext_of_const d
  intro U g r h
  have he := (hd g rfl r).mp h
  have hq : (p.restrict g rfl).move (r * q) = (p'.move q).restrict g rfl := by
    rw [← Frame.move_mul, he, Frame.restrict_move]
  rw [value_spec _ _ _ _ _ g rfl _ hq, ← Category.assoc g (value ..),
    value_spec _ _ _ _ _ g rfl r he, translate_mul, Category.assoc, Category.assoc]

private theorem value_self (p : Frame A (.id ρ) c) (y : T ⟶ (diagonalizable S X).X) :
    value hW hc p p y = y := by
  have he := value_spec hW hc p p y (𝟙 _) rfl 1 (Frame.move_one _)
  rw [Category.id_comp, Category.id_comp] at he
  apply (pointsEquiv S X T).injective
  apply MonoidHom.ext
  intro l
  rw [he, show l = Multiplicative.ofAdd l.toAdd from rfl, translate_eval, map_one]
  rfl

/-- Evaluating the extension on all tests gives an equivariant family. -/
private def family (p : Frame A (.id ρ) c) (y : T ⟶ (diagonalizable S X).X) :
    families A (.id ρ) c := by
  refine ⟨fun U g p' => pointsEquiv S X U
    (value hW (A.regular_comp hc g) (p.restrict g rfl) p' (g ≫ y)), ?_, ?_⟩
  · intro U V g p' h χ
    dsimp only
    rw [← pointsEquiv_naturality, ← value_natural hW _ _ _ _ h (Category.assoc h g c).symm
      (A.regular_comp hc (h ≫ g)), restrict_twice p g rfl h _ rfl, Category.assoc h g y]
  · intro U g p' q χ
    dsimp only
    rw [value_move, translate_eval]
    rfl

variable {M : GroupScheme A.base.bundle.left} (e : Evaluation A M)

private theorem eval_at_id (p : Frame A (.id ρ) c) (x : Over.mk c.left ⟶ M.X) :
    (e.inFrames (.id ρ) c x).val T (𝟙 T) (p.restrict (𝟙 T) rfl) = e.eval p x := by
  change e.eval (p.restrict (𝟙 T) rfl) (overParameter (𝟙 T) rfl ≫ x) = _
  apply MonoidHom.ext
  intro l
  rw [show l = Multiplicative.ofAdd l.toAdd from rfl, e.naturality]
  simp

private theorem injective (p : Frame A (.id ρ) c) (he : Function.Injective (e.inFrames (.id ρ) c))
    (hW : W.SimplyTransitive) (hc : c.left ⁻¹ᵁ A.regular = ⊤) : Function.Injective (e.eval p) := by
  intro x y hxy
  apply he
  apply Subtype.ext
  funext U g p'
  let t (z : Over.mk c.left ⟶ M.X) := (pointsEquiv S X U).symm
    (e.eval p' (overParameter g rfl ≫ z))
  change e.eval p' (overParameter g rfl ≫ x) = e.eval p' (overParameter g rfl ≫ y)
  apply (pointsEquiv S X U).symm.injective
  change t x = t y
  obtain ⟨d, hd⟩ := Frame.localMove hW (A.regular_comp hc g) (p.restrict g rfl) p'
  apply ConstantFinite.hom_ext_of_const d
  intro V h q hh
  have hf := (hd h (Category.assoc h g c).symm q).mp hh
  rw [restrict_twice p g rfl h _ rfl] at hf
  apply (pointsEquiv S X V).injective
  apply MonoidHom.ext
  intro l
  rw [show l = Multiplicative.ofAdd l.toAdd from rfl, pointsEquiv_naturality,
    pointsEquiv_naturality]
  unfold t
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, ← e.naturality h
    (Category.assoc h g c).symm, ← e.naturality h (Category.assoc h g c).symm,
    ← hf, e.move, e.move]
  have eq (z : Over.mk c.left ⟶ M.X) :
      overParameter h (Category.assoc h g c).symm ≫ overParameter g rfl ≫ z =
        overParameter (h ≫ g) rfl ≫ z := by rw [← Category.assoc]; rfl
  rw [eq, eq, e.naturality, e.naturality, hxy]

end Extension

open Extension in
/-- In a regular frame, a fixed or root realization has all torus points
as values, each exactly once. -/
theorem Evaluation.bijective_of_regular {M : GroupScheme A.base.bundle.left}
    {e : Evaluation A M} (he : e.IsFixed ∨ e.IsRoot) (hW : W.SimplyTransitive)
    (hc : c.left ⁻¹ᵁ A.regular = ⊤) (p : Frame A (.id ρ) c) : Function.Bijective (e.eval p) := by
  have hf : Function.Bijective (e.inFrames (.id ρ) c) := by
    rcases he with h | h
    · exact h (.id ρ) c
    obtain ⟨hi, hr⟩ := h (.id ρ) c
    refine ⟨hi, fun y => ?_⟩
    have hy := root_vacuous hW hc y
    rw [← hr] at hy
    exact hy
  refine ⟨Extension.injective e p hf.1 hW hc, fun y => ?_⟩
  obtain ⟨t, rfl⟩ := (pointsEquiv S X T).surjective y
  obtain ⟨z, hz⟩ := hf.2 (Extension.family hW hc p t)
  refine ⟨z, ?_⟩
  rw [← eval_at_id e p z, hz]
  change pointsEquiv S X T (value hW (A.regular_comp hc (𝟙 T)) (p.restrict (𝟙 T) rfl)
    (p.restrict (𝟙 T) rfl) (𝟙 T ≫ t)) = _
  rw [value_self, Category.id_comp]

section Descent

variable {B : Scheme.{u}} {E : Type*} [Group E]

/-- Natural multiplicative evaluations with the prescribed change of
characters present a group as a twist of the diagonalizable group. -/
private def asTwist (τ : EtaleRightTorsor B E) (b : E →* P.Aut) (N : GroupScheme B)
    (ev : ∀ {Z : Over B}, τ.F.obj (op Z) →
      ((Z ⟶ N.X) ≃* (Multiplicative X →* (Γ(Z.left, ⊤))ˣ)))
    (nat : ∀ {Z Z' : Over B} (m : Z' ⟶ Z) (p : τ.F.obj (op Z)) (y : Z ⟶ N.X) (χ : X),
      ev (τ.F.map m.op p) (m ≫ y) (.ofAdd χ) =
        Units.map m.left.appTop.hom.toMonoidHom (ev p y (.ofAdd χ)))
    (chg : ∀ {Z : Over B} (p : τ.F.obj (op Z)) (q : E) (y : Z ⟶ N.X) (χ : X),
      ev (τ.act p (LocallyConstant.const Z.left q)) y (.ofAdd χ) =
        ev p y (.ofAdd ((b q).weightEquiv χ))) :
    TwistedGroup τ (torusAction B b) where
  bundle := N
  chart {Z} p := (pointsEquiv B X Z).trans (ev p).symm
  naturality m p x := by
    apply (ev (τ.F.map m.op p)).injective
    apply MonoidHom.ext
    intro l
    rw [show l = Multiplicative.ofAdd l.toAdd from rfl, nat]
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, pointsEquiv_naturality]
  changeFrame {Z} p q x := by
    apply (ev (τ.act p (LocallyConstant.const Z.left q))).injective
    apply MonoidHom.ext
    intro l
    rw [show l = Multiplicative.ofAdd l.toAdd from rfl]
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [chg, MulEquiv.apply_symm_apply]
    change _ = pointsEquiv B X Z (x ≫ (diagonalizableMap B
      (b q).weightEquiv.symm.toAddEquiv.toAddMonoidHom).hom.hom) _
    rw [pointsEquiv_diagonalizableMap]
    change _ = pointsEquiv B X Z x (.ofAdd ((b q).weightEquiv.symm ((b q).weightEquiv l.toAdd)))
    rw [LinearEquiv.symm_apply_apply]

variable {r : B ⟶ S} {b : Over.mk r ⟶ A.base.bundle}
  {M : GroupScheme A.base.bundle.left} {e : Evaluation A M}
  (h : ∀ (T : Over S) (c : T ⟶ A.base.bundle), c.left ⁻¹ᵁ A.regular = ⊤ →
    ∀ p : Frame A (.id ρ) c, Function.Bijective (e.eval p))
  (hb : b.left ⁻¹ᵁ A.regular = ⊤)

private def baseEval {Z : Over B} (p : (pairPresheaf b).obj (op Z)) :
    (Z ⟶ ((baseChange b.left).obj M).X) ≃* (Multiplicative X →* (Γ(Z.left, ⊤))ˣ) :=
  (baseChangePointsEquiv b.left M Z).trans
    (MulEquiv.ofBijective (e.eval (Frame.ofLift (pairFrame p) (pairLift p)))
      (h _ (parameter b Z) (A.regular_comp hb _) _))

private theorem baseEval_natural {Z Z' : Over B} (m : Z' ⟶ Z) (p : (pairPresheaf b).obj (op Z))
    (y : Z ⟶ ((baseChange b.left).obj M).X) (χ : X) :
    baseEval h hb ((pairPresheaf b).map m.op p) (m ≫ y) (.ofAdd χ) =
      Units.map m.left.appTop.hom.toMonoidHom (baseEval h hb p y (.ofAdd χ)) := by
  have hm : (Over.map r).map m ≫ parameter b Z = parameter b Z' := by
    rw [parameter, parameter, ← Category.assoc]
    exact congrArg (· ≫ b) (Over.OverMorphism.ext (Over.w m))
  rw [pairPresheaf_map]
  simp only [baseEval, MulEquiv.trans_apply, MulEquiv.ofBijective_apply,
    pairFrame_mkPair, pairLift_mkPair, baseChangePointsEquiv_naturality]
  rw [Frame.ofLift_restrict m _ _ hm]
  exact e.naturality _ hm _ _ χ

private theorem baseEval_change {Z : Over B} (p : (pairPresheaf b).obj (op Z))
    (W : A.Weyl) (q : P.weylGroup ⋊[weylAction a] D)
    (y : Z ⟶ ((baseChange b.left).obj M).X) (χ : X) :
    baseEval h hb (pairAct W p (LocallyConstant.const Z.left q)) y (.ofAdd χ) =
      baseEval h hb p y (.ofAdd ((weylLift a q).weightEquiv χ)) := by
  rw [← mkPair_eta p, pairAct_const]
  simp only [baseEval, MulEquiv.trans_apply, MulEquiv.ofBijective_apply,
    pairFrame_mkPair, pairLift_mkPair, Frame.ofLift_move]
  exact e.move _ q _ χ

include h hb in
private theorem existsUnique_match (hW : W.SimplyTransitive)
    (hl : ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) B, ∀ i : 𝒰.I₀,
      Nonempty (ρ.F.obj (op ((Over.map r).obj (Over.mk (𝒰.f i)))) ×
        LiftOver b (Over.mk (𝒰.f i)))) (L : CameralTorus W b) :
    ∃! d : (baseChange b.left).obj M ≅ L.group.toGrp, e.MatchesTorus b L d := by
  let τ := pairTorsor W b hW hb hl
  let F := asTwist τ (weylLift a) ((baseChange b.left).obj M) (baseEval h hb)
    (baseEval_natural h hb) (fun p q => baseEval_change h hb p W q)
  let G := asTwist τ (weylLift a) L.group.toGrp
    (fun p => L.eval (pairFrame p) (pairLift p))
    (fun m p => L.naturality m (pairFrame p) (pairLift p)) (by
      intro Z p q y χ
      change L.eval (pairFrame (pairAct W p (LocallyConstant.const Z.left q)))
        (pairLift (pairAct W p (LocallyConstant.const Z.left q))) y _ = _
      rw [← mkPair_eta p, pairAct_const]
      exact L.change _ _ q y χ)
  have hF {Z : Over B} (p : (pairPresheaf b).obj (op Z)) (t : Z ⟶ (diagonalizable B X).X) :
      baseEval h hb p (F.chart p t) = pointsEquiv B X Z t := MulEquiv.apply_symm_apply _ _
  have hG {Z : Over B} (p : (pairPresheaf b).obj (op Z)) (t : Z ⟶ (diagonalizable B X).X) :
      L.eval (pairFrame p) (pairLift p) (G.chart p t) = pointsEquiv B X Z t :=
    MulEquiv.apply_symm_apply _ _
  refine ⟨TwistedGroup.comparison twistMap F G, ?_, ?_⟩
  · intro Z s x y
    obtain ⟨t, rfl⟩ := (F.chart (mkPair s x)).surjective y
    rw [TwistedGroup.comparison_apply]
    exact (hG (mkPair s x) t).trans (hF (mkPair s x) t).symm
  · intro d hd
    apply TwistedGroup.comparison_unique twistMap F G
    intro Z p t
    apply (L.eval (pairFrame p) (pairLift p)).injective
    exact (hd Z (pairFrame p) (pairLift p) (F.chart p t)).trans ((hF p t).trans (hG p t).symm)

end Descent
end Cameral

/-- Both cameral realizations have bijective evaluation in every regular
frame and identify canonically with the associated torus. -/
theorem cameralRegularEvaluation : CameralRegularEvaluationStatement.{u,v,w,z} := by
  intro k _ X _ _ _ I _ Y _ _ _ P _ b hk S f D _ ρ a A M e he
  obtain ⟨W₀⟩ := toralTwistWeyl f ρ a A
  have hw := toralTwistTorsor k P b hk f ρ a A
  have h (T : Over S) (c : T ⟶ A.base.bundle) (hc : c.left ⁻¹ᵁ A.regular = ⊤)
      (p : Cameral.Frame A (.id ρ) c) :=
    Cameral.Evaluation.bijective_of_regular he (hw W₀) hc p
  refine ⟨h, ?_⟩
  intro W B r c hc L
  exact Cameral.existsUnique_match h hc (hw W) (locally_frame_lift b hk c hc) L

end Langlands.Ngo
