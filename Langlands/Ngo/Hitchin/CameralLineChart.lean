import Langlands.Ngo.Hitchin.CameralTorusChart
import Langlands.Ngo.Hitchin.RegularTorusGeometry
import Langlands.Ngo.CameralDilation

/-! # Line twists of the chart from regular cameral evaluation -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {B : Scheme.{u}} {X : Over B} {k : Type u} [Field k]
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {a : Θ →* R.Aut} {f : X.left ⟶ Spec (.of k)} {A : ToralTwist f ρ a}
  {P : Over X.left} (s : ρ.F.obj (op P))
  {J : CommGroupScheme A.base.bundle.left} (e : Cameral.Evaluation A J.toGrp)
  (he : e.Regular) {d : ToralDilation k R} (E : A.Dilation d)
  {σ : Dilation ((Over.map A.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
  (hd : CameralDilationStatement.{u,v,w,z})

attribute [local instance] finite_weylGroup

/-- The simultaneous scaling law descends from cameral frames to torus frames. -/
theorem cameralTorusChart_respectsDilation (hd : CameralDilationStatement.{u,v,w,z})
    (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ) :
    (cameralTorusChart s e he).RespectsDilation (.ofGm E.spaceAction) (.ofGm E.baseAction) σ := by
  intro V F r F' g g' hb hw hg
  rw [cameralTorusChart_ev, cameralTorusChart_ev]
  let c := (Dilation.ofGm E.baseAction).act r (basePoint V)
  let T := Over.mk c.left
  let i : (Over.map A.base.bundle.hom).obj V ⟶ (Over.map A.base.bundle.hom).obj T :=
    Over.homMk (𝟙 V.left) ((Category.id_comp (c.left ≫ A.base.bundle.hom)).trans (Over.w c))
  have hi : i ≫ basePoint T = c := Over.OverMorphism.ext (Category.id_comp c.left)
  let p' := (F'.cameral s).restrict i hi
  have hp : p'.lift = (Dilation.ofGm E.spaceAction).act r (F.cameral s).lift := by
    unfold p'
    rw [Cameral.Frame.restrict_lift, RegularTorusFrame.cameral_lift,
      RegularTorusFrame.cameral_lift]
    exact Over.OverMorphism.ext ((Category.id_comp F'.b).trans hb)
  have hs : p'.s = (F.cameral s).s := by
    have w : i ≫ F'.outerPoint = F.outerPoint :=
      Over.OverMorphism.ext ((Category.id_comp F'.w).trans hw)
    change ρ.F.map i.op (ρ.F.map F'.outerPoint.op s) = ρ.F.map F.outerPoint.op s
    rw [← w, op_comp, ρ.F.map_comp]
    rfl
  refine Eq.trans ?_ (hd e he E σ h (c := basePoint V) F.regular_preimage (F.cameral s) r
    p' g g' hp hs hg)
  apply MonoidHom.ext
  intro χ
  have hn := e.naturality i hi (F'.cameral s) g' χ.toAdd
  have hj : Cameral.overParameter i hi = 𝟙 T := rfl
  rw [hj, Category.id_comp] at hn
  refine Eq.trans ?_ hn.symm
  apply Units.ext
  change _ = (Scheme.Hom.appTop (𝟙 V.left)).hom _
  rw [Scheme.Hom.id_appTop]
  rfl

variable (ht : TwistedTorusChartStatement.{u,v,w,z})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
  (W : A.Weyl) (D : LineBundle X.left)

/-- The chart obtained by twisting regular cameral evaluation along a line bundle. -/
def cameralLineChart : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P
    (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) M :=
  (ht E D W s hs h (cameralTorusChart s e he) (cameralTorusChart_respectsDilation s e he E hd h)
    (cameralTorusChart_respectsDeck s e he hs W)).exists.choose

include hd ht hs in
theorem cameralLineChart_spec :
    (cameralTorusChart s e he).IsLineTwist E D h (cameralLineChart s e he E h hd ht hs W D) ∧
    (cameralLineChart s e he E h hd ht hs W D).RespectsDeck a (W.deckSections s hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D) :=
  (ht E D W s hs h (cameralTorusChart s e he) (cameralTorusChart_respectsDilation s e he E hd h)
    (cameralTorusChart_respectsDeck s e he hs W)).exists.choose_spec

include s he hd ht hs W in
theorem cameralLineChart_geometricallyConnected [Module.Free ℤ M] [Module.Finite ℤ M]
    [Surjective ((E.twistedCover D).left ∣_ E.twistedRegular D)] [Surjective P.hom] :
    GeometricallyConnected ((h.commGroup (scalarTwist σ D)
      (scalarTwist (.ofGm E.baseAction) D)).X.hom ∣_ E.twistedRegular D) :=
  (cameralLineChart s e he E h hd ht hs W D).geometricallyConnected

end Langlands.Ngo.Hitchin
