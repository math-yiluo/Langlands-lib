import Langlands.Ngo.Hitchin.LineTwistGroup
import Langlands.GroupScheme.SectionScalingPoints

/-! # Evaluation of the twisted comparison in the stabilizer -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {W W' C V : Over Y} {D : LineBundle Y} {G : GroupScheme Y}

namespace LineFrame

/-- The sieve of maps from schemes carrying a frame of the line bundle. -/
def sieve (D : LineBundle Y) (W : Over Y) : Sieve W where
  arrows U _ := Nonempty (LineFrame D U)
  downward_closed he f := ⟨he.some.restrict f⟩

private theorem sheaf (D : LineBundle Y) (W C : Over Y) :
    Presieve.IsSheafFor (yoneda.obj C) (sieve D W).arrows := by
  apply GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj C)
    (J := Scheme.fppfTopology.over Y)
  choose Z q hq eq hmem using exists_framed_neighborhood D W
  let 𝒰 : W.left.OpenCover := {
    I₀ := W.left
    X z := (Z z).left
    f z := (q z).left
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun z => ⟨z, hmem z⟩, hq⟩ }
  have hm : Sieve.ofArrows Z q ∈ Scheme.fppfTopology.over Y W := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _
      𝒰.mem_grothendieckTopology
  apply (Scheme.fppfTopology.over Y).superset_covering ?_ hm
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact eq

theorem hom_ext (D : LineBundle Y) {x y : W ⟶ C}
    (h : ∀ {U : Over Y} (p : U ⟶ W), LineFrame D U → p ≫ x = p ≫ y) : x = y := by
  apply (sheaf D W C).isSeparatedFor.ext
  intro U p hp
  exact h p hp.some

/-- Descent for a rule whose value is independent of the choice of line frame. -/
theorem existsUnique_descend (D : LineBundle Y)
    (v : ∀ {U : Over Y}, (U ⟶ W) → LineFrame D U → (U ⟶ C))
    (hv : ∀ {U U' : Over Y} (p : U ⟶ W) (q : U' ⟶ U) (e : LineFrame D U)
      (e' : LineFrame D U'), q ≫ v p e = v (q ≫ p) e') :
    ∃! x : W ⟶ C, ∀ {U : Over Y} (p : U ⟶ W) (e : LineFrame D U), p ≫ x = v p e := by
  let s : Presieve.FamilyOfElements (yoneda.obj C) (sieve D W).arrows :=
    fun _ p hp => v p hp.some
  have hs : s.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro U U' p q hp
    exact (hv p q hp.some ((sieve D W).downward_closed hp q).some).symm
  let x : W ⟶ C := (sheaf D W C).amalgamate s hs
  have hx {U : Over Y} (p : U ⟶ W) (e : LineFrame D U) : p ≫ x = v p e := by
    have he : (sieve D W) p := ⟨e⟩
    refine ((sheaf D W C).valid_glue hs p he).trans ?_
    simpa only [Category.id_comp] using hv p (𝟙 U) he.some e
  exact ⟨x, hx, fun y hy => hom_ext D fun p e => (hy p e).trans (hx p e).symm⟩

end LineFrame

/-- A group over the parameter scheme acts in the stabilizers, naturally
in the test scheme and equivariantly for conjugation in the ambient group. -/
structure StabilizerEvaluation (b : SchemeAction G V) (χ : V ⟶ C) (J : GroupScheme C.left) where
  eval {W : Over Y} (x : W ⟶ V) (c : W ⟶ C) (hc : c = x ≫ χ) :
    (Over.mk c.left ⟶ J.X) →* (W ⟶ G.X)
  naturality {W W' : Over Y} (p : W' ⟶ W) (x : W ⟶ V) (c : W ⟶ C) (hc : c = x ≫ χ)
    (j : Over.mk c.left ⟶ J.X) (x' : W' ⟶ V) (c' : W' ⟶ C) (hc' : c' = x' ≫ χ)
    (j' : Over.mk c'.left ⟶ J.X) (hx : p ≫ x = x') (hj : p.left ≫ j.left = j'.left) :
    p ≫ eval x c hc j = eval x' c' hc' j'
  fixed {W : Over Y} (x : W ⟶ V) (c : W ⟶ C) (hc : c = x ≫ χ) (j : Over.mk c.left ⟶ J.X) :
    b.act (eval x c hc j) x = x
  conjugate {W : Over Y} (g : W ⟶ G.X) (x : W ⟶ V) (c : W ⟶ C)
    (hc : c = x ≫ χ) (hc' : c = b.act g x ≫ χ) (j : Over.mk c.left ⟶ J.X) :
    eval (b.act g x) c hc' j = g * eval x c hc j * g⁻¹

namespace StabilizerEvaluation

variable {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}

/-- The comparison from the section group to the universal stabilizer. -/
def ofSection (hf : IsEquivariantExtension b χ ε f) :
    StabilizerEvaluation b χ (fibreGroup b ε) where
  eval := Scaling.evalHom f
  naturality p x c hc j x' c' hc' j' hx hj := by
    rw [Scaling.evalHom_apply, Scaling.evalHom_apply]
    exact Scaling.eval_naturality p _ _ _ _ _ _ (Over.OverMorphism.ext hj) hx
  fixed x c hc j := by
    rw [Scaling.evalHom_apply]
    exact Scaling.eval_fixed _ _ _
  conjugate g x c hc hc' j := by
    rw [Scaling.evalHom_apply, Scaling.evalHom_apply]
    exact hf g x j.left (j.w.trans (congrArg Over.Hom.left hc))
      (j.w.trans (congrArg Over.Hom.left hc'))

variable {J : GroupScheme C.left} (A : StabilizerEvaluation b χ J)

/-- Scaling the section group and the field together leaves the evaluated
ambient group element unchanged. -/
def Compatible (α : Dilation V) (σ : Dilation ((Over.map C.hom).obj J.X)) : Prop :=
  ∀ {W : Over Y} (r : Γ(W.left, ⊤)ˣ) (x : W ⟶ V) (c c' : W ⟶ C)
    (hc : c = x ≫ χ) (hc' : c' = α.act r x ≫ χ) (j : Over.mk c.left ⟶ J.X)
    (j' : Over.mk c'.left ⟶ J.X), (σ.act r (totalPoint (J := J) c j)).left = j'.left →
      A.eval (α.act r x) c' hc' j' = A.eval x c hc j

variable {a : SchemeAction (Gm Y).toGrp V} {d : SchemeAction (Gm Y).toGrp C}
  {s : SchemeAction (Gm Y).toGrp (Scaling.total b ε)}

/-- The first two scaling identities supply the group dilation. -/
theorem groupDilation (hs : IsSectionScaling b χ ε f a d s) :
    GroupDilation (fibreGroup b ε) (.ofGm d) (.ofGm s) where
  overBase := (Dilation.ofGm_equivariant_iff _ _ _).mpr hs.1
  onFiber {W} r := hs.2.1 ((Gm.pointsEquiv Y W).symm r)

/-- The last scaling identity supplies compatibility of evaluation. -/
theorem compatible_ofSection (hf : IsEquivariantExtension b χ ε f)
    (hs : IsSectionScaling b χ ε f a d s) :
    (ofSection hf).Compatible (.ofGm a) (.ofGm s) := by
  intro W r x c c' hc hc' j j' hj
  let t := (Gm.pointsEquiv Y W).symm r
  change c' = a.act t x ≫ χ at hc'
  change Scaling.evalHom f (a.act t x) c' hc' j' = Scaling.evalHom f x c hc j
  rw [Scaling.evalHom_apply, Scaling.evalHom_apply]
  have he : totalPoint (J := fibreGroup b ε) c' j' =
      s.act ((Gm.pointsEquiv Y W).symm r) (totalPoint (J := fibreGroup b ε) c j) :=
    Over.OverMorphism.ext hj.symm
  have hp := (Scaling.totalPoint_param c' j').trans hc'
  rw [he] at hp
  have h₁ := Scaling.eval_naturality (f := f) (𝟙 W) _ (a.act t x)
    ((Scaling.totalPoint_param c' j').trans hc') _ _ hp
    ((Category.id_comp _).trans he) (Category.id_comp _)
  rw [Category.id_comp] at h₁
  refine h₁.trans ?_
  exact hs.2.2 t x (totalPoint (J := fibreGroup b ε) c j)
    (congrArg Over.Hom.left ((Scaling.totalPoint_param c j).trans hc)) (congrArg Over.Hom.left hp)

end StabilizerEvaluation

variable {J : GroupScheme C.left} {δ : Dilation C} {σ : Dilation ((Over.map C.hom).obj J.X)}
  (h : GroupDilation J δ σ) (E : LineTwist σ D) (T : LineTwist δ D)

namespace GroupDilation

private def changeBase {c c' : W ⟶ C} (eq : c = c') :
    (Over.mk c.left ⟶ J.X) →* (Over.mk c'.left ⟶ J.X) := by
  subst c'
  exact MonoidHom.id _

private theorem changeBase_left {c c' : W ⟶ C} (eq : c = c') (j : Over.mk c.left ⟶ J.X) :
    (changeBase (J := J) eq j).left = j.left := by
  subst c'
  rfl

private def test (c : W ⟶ T.bundle) (p : W' ⟶ W) :
    W' ⟶ (Over.map T.bundle.hom).obj (Over.mk c.left) :=
  Over.homMk p.left (by
    change p.left ≫ c.left ≫ T.bundle.hom = W'.hom
    rw [Over.w, Over.w])

private theorem test_base (c : W ⟶ T.bundle) (p : W' ⟶ W) :
    test T c p ≫ basePoint (Z := T.bundle) (Over.mk c.left) = p ≫ c := by ext1; rfl

/-- The fibre coordinate in the frame `e` of a test over the source of `c`. -/
def fiberCoord (c : W ⟶ T.bundle) (p : W' ⟶ W) (e : LineFrame D W') :
    (Over.mk c.left ⟶ (h.group E T).X) →* (Over.mk (T.chart e (p ≫ c)).left ⟶ J.X) :=
  (changeBase (J := J) (congrArg (T.chart e) (test_base T c p))).comp
    (h.coord E T (Over.mk c.left) (test T c p) e)

/-- The underlying point of the total space over the source of `c`. -/
def forgetBase (c : W ⟶ T.bundle) (j : Over.mk c.left ⟶ (h.group E T).X) : W ⟶ E.bundle :=
  Over.homMk j.left (by
    erw [← Over.w (Dilation.Equivariant.map h.overBase E T), ← Category.assoc]
    exact (congrArg (· ≫ T.bundle.hom) j.w).trans c.w)

theorem fiberCoord_total (c : W ⟶ T.bundle) (p : W' ⟶ W) (e : LineFrame D W')
    (j : Over.mk c.left ⟶ (h.group E T).X) :
    totalPoint (J := J) _ (h.fiberCoord E T c p e j) = E.chart e (p ≫ h.forgetBase E T c j) := by
  ext1
  change (h.fiberCoord E T c p e j).left = _
  rw [fiberCoord, MonoidHom.comp_apply, changeBase_left, h.coord_left]
  rfl

end GroupDilation

namespace StabilizerEvaluation

variable {b : SchemeAction G V} {χ : V ⟶ C} {α : Dilation V}
  (A : StabilizerEvaluation b χ J) (H : A.Compatible α σ)
  (u : α.Equivariant δ χ) (B : LineTwist α D)

private theorem eval_congr (x x' : W ⟶ V) (c : W ⟶ C) (hc : c = x ≫ χ) (hc' : c = x' ≫ χ)
    (j : Over.mk c.left ⟶ J.X) (hx : x = x') : A.eval x c hc j = A.eval x' c hc' j := by
  subst x'
  rfl

theorem chart_base (x : W ⟶ B.bundle) (c : W ⟶ T.bundle) (hc : c = x ≫ u.map B T)
    (p : W' ⟶ W) (e : LineFrame D W') :
    T.chart e (p ≫ c) = B.chart e (p ≫ x) ≫ χ := by
  rw [hc, ← Category.assoc, u.map_chart]

/-- Compute the homomorphism in one frame using the untwisted comparison. -/
def frameEval (x : W ⟶ B.bundle) (c : W ⟶ T.bundle) (hc : c = x ≫ u.map B T)
    (p : W' ⟶ W) (e : LineFrame D W') :
    (Over.mk c.left ⟶ (h.group E T).X) →* (W' ⟶ G.X) :=
  (A.eval _ _ (chart_base T u B x c hc p e)).comp (h.fiberCoord E T c p e)

include H in
private theorem frameEval_change (x : W ⟶ B.bundle) (c : W ⟶ T.bundle)
    (hc : c = x ≫ u.map B T) (j : Over.mk c.left ⟶ (h.group E T).X)
    (p : W' ⟶ W) (e e' : LineFrame D W') :
    A.frameEval h E T u B x c hc p e' j = A.frameEval h E T u B x c hc p e j := by
  have he : (σ.act (e.ratio e') (totalPoint (J := J) _ (h.fiberCoord E T c p e j))).left =
      (h.fiberCoord E T c p e' j).left := by
    rw [h.fiberCoord_total, ← E.chart_change]
    have eq := congrArg Over.Hom.left (h.fiberCoord_total E T c p e' j)
    exact eq.symm
  unfold frameEval
  simp only [MonoidHom.comp_apply]
  have eq := B.chart_change e e' (p ≫ x)
  refine (A.eval_congr _ _ _ _ ((chart_base T u B x c hc p e').trans
    (congrArg (· ≫ χ) eq)) _ eq).trans ?_
  exact H _ _ _ _ _ _ _ _ he

include H in
private theorem frameEval_natural {U : Over Y} (x : W ⟶ B.bundle) (c : W ⟶ T.bundle)
    (hc : c = x ≫ u.map B T) (j : Over.mk c.left ⟶ (h.group E T).X)
    (p : W' ⟶ W) (q : U ⟶ W') (e : LineFrame D W') (e' : LineFrame D U) :
    q ≫ A.frameEval h E T u B x c hc p e j = A.frameEval h E T u B x c hc (q ≫ p) e' j := by
  rw [A.frameEval_change h E T H u B x c hc j (q ≫ p) (e.restrict q) e']
  apply A.naturality
  · rw [B.chart_natural, Category.assoc]
  · have eq : q ≫ totalPoint (J := J) _ (h.fiberCoord E T c p e j) =
        totalPoint (J := J) _ (h.fiberCoord E T c (q ≫ p) (e.restrict q) j) := by
      rw [h.fiberCoord_total, h.fiberCoord_total, E.chart_natural, Category.assoc]
    have eq' := congrArg Over.Hom.left eq
    exact eq'

include H in
private theorem existsUnique_twistedEval (x : W ⟶ B.bundle) (c : W ⟶ T.bundle)
    (hc : c = x ≫ u.map B T) (j : Over.mk c.left ⟶ (h.group E T).X) :
    ∃! g : W ⟶ G.X, ∀ {U : Over Y} (p : U ⟶ W) (e : LineFrame D U),
      p ≫ g = A.frameEval h E T u B x c hc p e j :=
  LineFrame.existsUnique_descend D (fun p e => A.frameEval h E T u B x c hc p e j)
    (A.frameEval_natural h E T H u B x c hc j)

/-- Evaluation in the ambient group after descending along the line frames. -/
def twistedEval (x : W ⟶ B.bundle) (c : W ⟶ T.bundle) (hc : c = x ≫ u.map B T) :
    (Over.mk c.left ⟶ (h.group E T).X) →* (W ⟶ G.X) where
  toFun j := (A.existsUnique_twistedEval h E T H u B x c hc j).choose
  map_one' := by
    apply LineFrame.hom_ext D
    intro U p e
    rw [(A.existsUnique_twistedEval h E T H u B x c hc 1).choose_spec.1 p e,
      map_one, MonObj.comp_one]
  map_mul' i j := by
    apply LineFrame.hom_ext D
    intro U p e
    rw [(A.existsUnique_twistedEval h E T H u B x c hc (i * j)).choose_spec.1 p e,
      map_mul, MonObj.comp_mul,
      (A.existsUnique_twistedEval h E T H u B x c hc i).choose_spec.1 p e,
      (A.existsUnique_twistedEval h E T H u B x c hc j).choose_spec.1 p e]

theorem twistedEval_chart (x : W ⟶ B.bundle) (c : W ⟶ T.bundle) (hc : c = x ≫ u.map B T)
    (j : Over.mk c.left ⟶ (h.group E T).X) (p : W' ⟶ W) (e : LineFrame D W') :
    p ≫ A.twistedEval h E T H u B x c hc j =
      A.eval _ _ (chart_base T u B x c hc p e) (h.fiberCoord E T c p e j) :=
  (A.existsUnique_twistedEval h E T H u B x c hc j).choose_spec.1 p e

private theorem twistedEval_naturality (p : W' ⟶ W) (x : W ⟶ B.bundle) (c : W ⟶ T.bundle)
    (hc : c = x ≫ u.map B T) (j : Over.mk c.left ⟶ (h.group E T).X)
    (x' : W' ⟶ B.bundle) (c' : W' ⟶ T.bundle) (hc' : c' = x' ≫ u.map B T)
    (j' : Over.mk c'.left ⟶ (h.group E T).X) (hx : p ≫ x = x') (hj : p.left ≫ j.left = j'.left) :
    p ≫ A.twistedEval h E T H u B x c hc j = A.twistedEval h E T H u B x' c' hc' j' := by
  apply LineFrame.hom_ext D
  intro U q e
  rw [← Category.assoc, A.twistedEval_chart h E T H u B x c hc j (q ≫ p) e,
    A.twistedEval_chart h E T H u B x' c' hc' j' q e]
  have he : p ≫ h.forgetBase E T c j = h.forgetBase E T c' j' := Over.OverMorphism.ext hj
  have ht : totalPoint (J := J) _ (h.fiberCoord E T c (q ≫ p) e j) =
      totalPoint (J := J) _ (h.fiberCoord E T c' q e j') := by
    rw [h.fiberCoord_total, h.fiberCoord_total, Category.assoc, he]
  rw [← Category.id_comp (A.eval _ _ _ (h.fiberCoord E T c (q ≫ p) e j))]
  apply A.naturality
  · rw [Category.id_comp, Category.assoc, hx]
  · have ht' := congrArg Over.Hom.left ht
    exact (Category.id_comp _).trans ht'

variable (hb : α.Commutes b)

/-- Descent of a comparison compatible with scaling to a comparison over
the twisted characteristic map. -/
def twist : StabilizerEvaluation (hb.action B) (u.map B T) (h.group E T) where
  eval := A.twistedEval h E T H u B
  naturality := A.twistedEval_naturality h E T H u B
  fixed x c hc j := by
    apply B.chart_ext
    intro U p e
    rw [SchemeAction.naturality, hb.action_chart, A.twistedEval_chart h E T H u B x c hc j p e]
    exact A.fixed _ _ _ _
  conjugate g x c hc hc' j := by
    apply LineFrame.hom_ext D
    intro U p e
    rw [A.twistedEval_chart h E T H u B _ c hc' j p e, MonObj.comp_mul, MonObj.comp_mul,
      GrpObj.comp_inv, A.twistedEval_chart h E T H u B x c hc j p e]
    have he : B.chart e (p ≫ (hb.action B).act g x) = b.act (p ≫ g) (B.chart e (p ≫ x)) := by
      rw [SchemeAction.naturality, hb.action_chart]
    refine (A.eval_congr _ _ _ _ ((chart_base T u B _ c hc' p e).trans
      (congrArg (· ≫ χ) he)) _ he).trans ?_
    exact A.conjugate _ _ _ _ _ _

end StabilizerEvaluation
end Langlands.Ngo.Hitchin
