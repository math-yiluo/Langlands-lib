import Langlands.Ngo.Hitchin.TwistedTorusChart
import Langlands.Ngo.Hitchin.PointedTorsor
import Langlands.GroupScheme.Lie.VectorBaseChange

/-! # Base change of the regular torus chart and toral action -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u v w z

namespace Langlands.Ngo.Hitchin

variable {B B' : Scheme.{u}} {X : Over B} {X' : Over B'} (q : X'.left ⟶ X.left)
  {C T P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
  {V : Over ((Over.pullback q).obj C).left} {M : Type u} [AddCommGroup M]

/-- Forget the change of base on both the toral lift and the outer frame. -/
def RegularTorusFrame.project
    (F : RegularTorusFrame (pullback.fst C.hom q ⁻¹ᵁ rs) ((Over.pullback q).map π)
      ((Over.pullback q).obj P) V) :
    RegularTorusFrame rs π P ((Over.map (pullback.fst C.hom q)).obj V) where
  b := F.b ≫ pullback.fst T.hom q
  w := F.w ≫ pullback.fst P.hom q
  toral := by
    have eq := congrArg (· ≫ pullback.fst C.hom q) F.toral
    simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst] at eq
    exact (Category.assoc _ _ _).trans eq
  regular := by
    rintro _ ⟨x, rfl⟩
    exact F.regular ⟨x, rfl⟩
  outer := by
    change _ = (V.hom ≫ pullback.fst C.hom q) ≫ C.hom
    simp only [Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) F.outer).trans (Category.assoc _ _ _))

private theorem frame_eq {U : Over C.left} (F G : RegularTorusFrame rs π P U)
    (hb : F.b = G.b) (hw : F.w = G.w) : F = G := by
  cases F
  cases G
  congr

/-- Evaluate a point of the base-changed group by adjunction in the
projected frame. The character lattice and the units do not change. -/
def RegularTorusChart.pullback (H : RegularTorusChart rs π P J M) :
    RegularTorusChart (Limits.pullback.fst C.hom q ⁻¹ᵁ rs) ((Over.pullback q).map π)
      ((Over.pullback q).obj P) ((CommGroupScheme.baseChange (Limits.pullback.fst C.hom q)).obj J) M where
  ev {V} F := (baseChangePointsEquiv (Limits.pullback.fst C.hom q) J.toGrp V).trans
    (H.ev (F.project q))
  natural := by
    intro V U F i g χ
    have ht := H.natural (F.project q) ((Over.map (Limits.pullback.fst C.hom q)).map i)
      (baseChangePointsEquiv (Limits.pullback.fst C.hom q) J.toGrp V g) χ
    refine Eq.trans ?_ ht
    refine congrArg₂ (fun E x => H.ev (V := (Over.map (Limits.pullback.fst C.hom q)).obj U)
      E x (Multiplicative.ofAdd χ)) (frame_eq _ _ ?_ ?_) ?_
    · exact Category.assoc _ _ _
    · exact Category.assoc _ _ _
    · exact GroupScheme.baseChangePointsEquiv_naturality _ _ i g

/-- The pulled back cover and action have the same regular torsor properties.
The chart obtained by adjunction retains the Weyl and outer change of frame. -/
def TorusChartBaseChangeStatement : Prop :=
  ∀ {B B' : Scheme.{u}} (X : Over B) (X' : Over B') (q : X'.left ⟶ X.left)
    {C T : Over X.left} (rs : C.left.Opens) (π : T ⟶ C)
    [IsFinite π.left] [Flat π.left] [Surjective π.left] [Etale (π.left ∣_ rs)]
    {L : GroupScheme X.left} (α : SchemeAction L T) (hπ : α.IsInvariant π),
    SimplyTransitiveOver X rs π α →
    let rs' := pullback.fst C.hom q ⁻¹ᵁ rs
    let π' := (Over.pullback q).map π
    let α' := Lie.pullAction q α
    IsFinite π'.left ∧ Flat π'.left ∧ Surjective π'.left ∧ Etale (π'.left ∣_ rs') ∧
    SimplyTransitiveOver X' rs' π' α' ∧
    ∃ hπ' : α'.IsInvariant π', ∀ {P : Over X.left} {J : CommGroupScheme C.left}
      {Θ : Type v} [Group Θ] {I : Type w} {M : Type u} [AddCommGroup M] {N : Type z}
      [AddCommGroup N] {R : RootDatum I M N} (a : Θ →* R.Aut) (Z : DeckSections P L (weylAction a))
      (H : RegularTorusChart rs π P J M),
      H.RespectsDeck a Z α hπ → (H.pullback q).RespectsDeck a (Z.pullback q) α' hπ'

end Langlands.Ngo.Hitchin
