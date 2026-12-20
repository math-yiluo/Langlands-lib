import Langlands.Ngo.Hitchin.RegularStabilizer

/-! # Identification of the stabilizer in all line frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.StabilizerEvaluation

private theorem bijective_on_test {S Z : Scheme.{u}} {U : S.Opens}
    {P Q : GroupScheme S} (f : P ⟶ Q) (hi : IsIso ((baseChange U.ι).map f))
    (x : Z ⟶ S) (hx : Set.range x ⊆ U) :
    Function.Bijective (fun j : Over.mk x ⟶ P.X => j ≫ f.hom.hom) := by
  rw [← U.range_ι] at hx
  let y := IsOpenImmersion.lift U.ι x hx
  suffices ∀ (T : Over U.toScheme),
      Function.Bijective (fun j : (Over.map U.ι).obj T ⟶ P.X => j ≫ f.hom.hom) by
    have he : y ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
    rw [← he]
    exact this (Over.mk y)
  intro T
  let r := ((baseChange U.ι).map f).hom.hom
  have : IsIso r := Functor.map_isIso (Grp.forget _) ((baseChange U.ι).map f)
  apply (Function.Bijective.of_comp_iff _ (baseChangePointsEquiv U.ι P T).bijective).mp
  have hr : Function.Bijective (fun a : T ⟶ ((baseChange U.ι).obj P).X => a ≫ r) := by
    convert ((Iso.refl T).homCongr (asIso r)).bijective using 1
    funext a
    rw [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, asIso_hom]
  convert (baseChangePointsEquiv U.ι Q T).bijective.comp hr using 1
  funext j
  exact (baseChangePointsEquiv_comp U.ι f T j).symm

variable {Y : Scheme.{u}} {C V W W' : Over Y} {G : GroupScheme Y}
  {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}

private theorem eval_iff (hf : IsEquivariantExtension b χ ε f) (x : W ⟶ V)
    (g : W ⟶ G.X) (hg : b.act g x = x)
    (j : Over.mk x.left ⟶ ((baseChange χ.left).obj (fibreGroup b ε)).X) :
    j ≫ f.hom.hom = (Over.homMk (stabLift b g x hg).left
      (congrArg Over.Hom.left (stabLift_stabProj b g x hg)) :
        Over.mk x.left ⟶ (stabilizerGroup b).X) ↔
    (ofSection hf).eval x (x ≫ χ) rfl
      (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left) j) = g := by
  let v := j ≫ f.hom.hom
  have hv : v.left ≫ (stabProj b).left = x.left := v.w
  let t : W ⟶ stab b := Over.homMk v.left (by
    rw [← (stabProj b).w, ← Category.assoc, hv, x.w])
  have ht : t ≫ stabProj b = x := Over.OverMorphism.ext hv
  have he : (ofSection hf).eval x (x ≫ χ) rfl
      (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left) j) = t ≫ stabGroup b := by
    change Scaling.evalHom f x _ rfl _ = _
    rw [Scaling.evalHom_apply]
    apply Over.OverMorphism.ext
    simp only [Scaling.eval, sectionValue, stabilizerValue, totalPoint, baseChangePointsEquiv_left,
      Over.homMk_left, Over.comp_left, t, v]
    have hj : j.left ≫ pullback.snd (fibreGroup b ε).X.hom χ.left = x.left := j.w
    congr 2
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans hj.symm
  rw [he]
  constructor
  · intro h
    have h' := congrArg Over.Hom.left h
    have eq : t = stabLift b g x hg := Over.OverMorphism.ext h'
    rw [eq, stabLift_stabGroup]
  · intro h
    have eq := stab_hom_ext b (h.trans (stabLift_stabGroup b g x hg).symm)
      (ht.trans (stabLift_stabProj b g x hg).symm)
    have h' := congrArg Over.Hom.left eq
    exact Over.OverMorphism.ext h'

theorem isRegularOn_ofSection (hf : IsEquivariantExtension b χ ε f)
    (hi : IsIso ((baseChange U.ι).map f)) : (ofSection hf).IsRegularOn U := by
  intro W x hx c hc g hg
  subst c
  have ha := (bijective_on_test f hi x.left hx).existsUnique
    (Over.homMk (stabLift b g x hg).left (congrArg Over.Hom.left (stabLift_stabProj b g x hg)))
  exact ((baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).toEquiv.existsUnique_congr
    (eval_iff hf x g hg)).mp ha

variable {J : GroupScheme C.left} {δ : Dilation C}
  {σ : Dilation ((Over.map C.hom).obj J.X)} {D : LineBundle Y}
  (h : GroupDilation J δ σ) (E : LineTwist σ D) (T : LineTwist δ D)

/-- Glue fibre coordinates in all line frames, retaining the specified parameter. -/
private theorem assemble (c : W ⟶ T.bundle)
    (k : ∀ {Z : Over Y} (p : Z ⟶ W) (e : LineFrame D Z),
      Over.mk (T.chart e (p ≫ c)).left ⟶ J.X)
    (hn : ∀ {Z Z' : Over Y} (p : Z ⟶ W) (e : LineFrame D Z) (q : Z' ⟶ Z),
      q ≫ totalPoint (J := J) _ (k p e) = totalPoint (J := J) _ (k (q ≫ p) (e.restrict q)))
    (hs : ∀ {Z : Over Y} (p : Z ⟶ W) (e e' : LineFrame D Z),
      totalPoint (J := J) _ (k p e') = σ.act (e.ratio e') (totalPoint (J := J) _ (k p e))) :
    ∃! j : Over.mk c.left ⟶ (h.group E T).X,
      ∀ {Z : Over Y} (p : Z ⟶ W) (e : LineFrame D Z), h.fiberCoord E T c p e j = k p e := by
  let a : TwistedPoint σ D W := {
    coord p e := totalPoint (J := J) _ (k p e)
    naturality := hn
    changeFrame := hs }
  let v := (E.points W).symm a
  have hv {Z : Over Y} (p : Z ⟶ W) (e : LineFrame D Z) :
      E.chart e (p ≫ v) = totalPoint (J := J) _ (k p e) := by
    change (E.points _ (p ≫ v)).coord (𝟙 _) e = _
    rw [E.points_natural, show E.points W v = a from Equiv.apply_symm_apply _ _]
    change a.coord (𝟙 Z ≫ p) e = _
    rw [Category.id_comp]
  have hbase : v ≫ Dilation.Equivariant.map h.overBase E T = c := by
    apply T.chart_ext
    intro Z p e
    rw [← Category.assoc, Dilation.Equivariant.map_chart h.overBase E T e (p ≫ v), hv]
    ext1
    exact (k p e).w
  have hbase' := congrArg Over.Hom.left hbase
  let j : Over.mk c.left ⟶ (h.group E T).X := Over.homMk v.left hbase'
  have hj : h.forgetBase E T c j = v := Over.OverMorphism.ext rfl
  refine ⟨j, ?_, ?_⟩
  · intro Z p e
    have e₁ := h.fiberCoord_total E T c p e j
    rw [hj, hv] at e₁
    have e₂ := congrArg Over.Hom.left e₁
    exact Over.OverMorphism.ext e₂
  · intro i hi
    have he : h.forgetBase E T c i = v := by
      apply E.chart_ext
      intro Z p e
      rw [← h.fiberCoord_total, hi, hv]
    have he' := congrArg Over.Hom.left he
    exact Over.OverMorphism.ext he'

variable {α : Dilation V} {A : StabilizerEvaluation b χ J}

private theorem chart_range (B : LineTwist α D) (hu : α.Stable U)
    {x : W ⟶ B.bundle} (hx : Set.range x.left ⊆ B.twistOpen U)
    (p : W' ⟶ W) (e : LineFrame D W') : Set.range (B.chart e (p ≫ x)).left ⊆ U := by
  rintro _ ⟨z, rfl⟩
  change z ∈ (B.chart e (p ≫ x)).left ⁻¹ᵁ U
  rw [← B.preimage_twistOpen hu]
  exact hx ⟨p.left z, rfl⟩

private theorem change_eval (H : A.Compatible α σ)
    (x x' : W ⟶ V) (c c' : W ⟶ C) (hc : c = x ≫ χ) (hc' : c' = x' ≫ χ)
    (r : Γ(W.left, ⊤)ˣ) (hx : x' = α.act r x) (j : Over.mk c.left ⟶ J.X)
    (j' : Over.mk c'.left ⟶ J.X) (hj : (σ.act r (totalPoint (J := J) c j)).left = j'.left) :
    A.eval x' c' hc' j' = A.eval x c hc j := by
  subst x'
  exact H _ _ _ _ _ _ _ _ hj

theorem IsRegularOn.twist (ha : A.IsRegularOn U) (hu : α.Stable U)
    (H : A.Compatible α σ) (u : α.Equivariant δ χ) (B : LineTwist α D) (hb : α.Commutes b) :
    (A.twist h E T H u B hb).IsRegularOn (B.twistOpen U) := by
  intro W x hx c hc g hg
  have loc {Z : Over Y} (p : Z ⟶ W) (e : LineFrame D Z) :
      ∃! j, A.eval _ _ (chart_base T u B x c hc p e) j = p ≫ g := by
    apply ha _ (chart_range B hu hx p e)
    rw [← hb.action_chart B, ← SchemeAction.naturality, hg]
  let k {Z : Over Y} (p : Z ⟶ W) (e : LineFrame D Z) := (loc p e).choose
  have hk {Z : Over Y} (p : Z ⟶ W) (e : LineFrame D Z) :
      A.eval _ _ (chart_base T u B x c hc p e) (k p e) = p ≫ g :=
    (loc p e).choose_spec.1
  have hn {Z Z' : Over Y} (p : Z ⟶ W) (e : LineFrame D Z) (q : Z' ⟶ Z) :
      q ≫ totalPoint (J := J) _ (k p e) = totalPoint (J := J) _ (k (q ≫ p) (e.restrict q)) := by
    have he : q ≫ T.chart e (p ≫ c) = T.chart (e.restrict q) ((q ≫ p) ≫ c) := by
      rw [T.chart_natural, Category.assoc]
    let y : Over.mk (T.chart (e.restrict q) ((q ≫ p) ≫ c)).left ⟶ J.X :=
      Over.homMk (q.left ≫ (k p e).left) (by
        have he' := congrArg Over.Hom.left he
        exact (Category.assoc q.left (k p e).left J.X.hom).trans
          ((congrArg (q.left ≫ ·) (k p e).w).trans he'))
    have ey : y = k (q ≫ p) (e.restrict q) := by
      apply (loc (q ≫ p) (e.restrict q)).unique _ (hk _ _)
      rw [Category.assoc q p g, ← hk p e]
      exact (A.naturality q _ _ (chart_base T u B x c hc p e) (k p e) _ _
        (chart_base T u B x c hc (q ≫ p) (e.restrict q)) y
        (by rw [B.chart_natural, Category.assoc]) rfl).symm
    rw [← ey]
    exact Over.OverMorphism.ext rfl
  have hs {Z : Over Y} (p : Z ⟶ W) (e e' : LineFrame D Z) :
      totalPoint (J := J) _ (k p e') = σ.act (e.ratio e') (totalPoint (J := J) _ (k p e)) := by
    obtain ⟨t, ht⟩ := h.onFiber (e.ratio e') (T.chart e (p ≫ c))
    let y : Over.mk (T.chart e' (p ≫ c)).left ⟶ J.X :=
      Over.homMk (t (k p e)).left (by
        rw [(t (k p e)).w]
        exact congrArg Over.Hom.left (T.chart_change e e' (p ≫ c)).symm)
    have ey : y = k p e' := by
      apply (loc p e').unique _ (hk _ _)
      exact (change_eval H _ _ _ _ (chart_base T u B x c hc p e) _ _
        (B.chart_change e e' (p ≫ x)) (k p e) y (ht _)).trans (hk _ _)
    rw [← ey]
    exact Over.OverMorphism.ext (ht _).symm
  obtain ⟨j, hj, hj'⟩ := assemble h E T c k hn hs
  refine ⟨j, ?_, ?_⟩
  · apply LineFrame.hom_ext D
    intro Z p e
    change p ≫ A.twistedEval h E T H u B x c hc j = _
    rw [A.twistedEval_chart h E T H u B x c hc j p e, hj]
    exact hk _ _
  · intro i hi
    apply hj'
    intro Z p e
    apply (loc p e).unique _ (hk _ _)
    rw [← A.twistedEval_chart h E T H u B x c hc i p e]
    exact congrArg (p ≫ ·) hi

theorem regularStabilizer : RegularStabilizerStatement.{u} := by
  constructor
  · intro Y C V G b χ ε U f hf hi
    exact isRegularOn_ofSection hf hi
  · intro Y C V G b χ J U α δ σ D A ha hu h E T H u B hb
    exact ha.twist h E T hu H u B hb

end Langlands.Ngo.Hitchin.StabilizerEvaluation
