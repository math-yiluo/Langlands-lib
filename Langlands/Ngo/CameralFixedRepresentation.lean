import Langlands.Ngo.CameralTwistedFixed
import Langlands.Ngo.CameralFixedChart
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-! # Group law and evaluation from representability of fixed families -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.Cameral

namespace FixedRepresentation

open CartesianMonoidalCategory in
/-- Multiplication on points for a group-valued presheaf in an arbitrary universe. -/
private theorem points_mul {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (F : Cᵒᵖ ⥤ CommGrpCat.{v}) {M : C}
    (r : (F ⋙ forget _).RepresentableBy M) {T : C} (x y : T ⟶ M) :
    letI := CommGrpObj.ofRepresentableBy M F r
    r.homEquiv' (x * y) = r.homEquiv' x * r.homEquiv' y := by
  change r.homEquiv' (lift x y ≫ r.homEquiv'.symm
    (r.homEquiv' (fst M M) * r.homEquiv' (snd M M))) = _
  rw [r.homEquiv'_comp, Equiv.apply_symm_apply, map_mul, ← r.homEquiv'_comp,
    ← r.homEquiv'_comp, lift_fst, lift_snd]

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut} (A : ToralTwist f ρ a)

private def param (T : Over A.base.bundle.left) :
    (Over.map A.base.bundle.hom).obj T ⟶ A.base.bundle := Over.homMk T.hom rfl

private theorem param_natural {T U : Over A.base.bundle.left} (g : U ⟶ T) :
    (Over.map A.base.bundle.hom).map g ≫ param A T = param A U :=
  Over.OverMorphism.ext (Over.w g)

/-- Read a family as a value on the category of schemes over the twisted quotient. -/
private def presheaf : (Over A.base.bundle.left)ᵒᵖ ⥤ CommGrpCat.{max (u+1) v} where
  obj T := CommGrpCat.of (families A (.id ρ) (param A T.unop))
  map g := CommGrpCat.ofHom (familyRes _ (param_natural A g.unop))
  map_id T := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    funext U g p
    exact value_congr y (Category.comp_id g) rfl rfl
  map_comp g h := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    funext U l p
    exact value_congr y (Category.assoc l ((Over.map A.base.bundle.hom).map h.unop)
      ((Over.map A.base.bundle.hom).map g.unop)).symm rfl rfl

variable (N : Over A.base.bundle.left)
  (e : ∀ {T : Over S} (c : T ⟶ A.base.bundle), (Over.mk c.left ⟶ N) ≃ families A (.id ρ) c)
  (he : ∀ {T U : Over S} {c : T ⟶ A.base.bundle} {b : U ⟶ A.base.bundle}
    (g : U ⟶ T) (h : g ≫ c = b) (x : Over.mk c.left ⟶ N),
    e b (overParameter g h ≫ x) = familyRes g h (e c x))

private def representation : (presheaf A ⋙ forget _).RepresentableBy N where
  homEquiv {T} := e (param A T)
  homEquiv_comp g x := he _ (param_natural A g) x

private abbrev group : CommGroupScheme A.base.bundle.left :=
  letI := CommGrpObj.ofRepresentableBy N (presheaf A) (representation A N e he)
  { X := N }

private theorem mul {T : Over S} (c : T ⟶ A.base.bundle)
    (x y : Over.mk c.left ⟶ N) :
    letI : GrpObj N := (group A N e he).grp
    e c (x * y) = e c x * e c y := by
  let : GrpObj N := (group A N e he).grp
  let U := Over.mk c.left
  let g : T ⟶ (Over.map A.base.bundle.hom).obj U :=
    Over.homMk (𝟙 T.left) ((Category.id_comp _).trans (Over.w c))
  have h : g ≫ param A U = c := Over.OverMorphism.ext (Category.id_comp _)
  have hi : overParameter g h = 𝟙 (Over.mk c.left) := rfl
  have nat (z : Over.mk c.left ⟶ N) : e c z = familyRes g h (e (param A U) z) := by
    have H := he g h z
    rw [hi, Category.id_comp] at H
    exact H
  have hmul : e (param A U) (x * y) = e (param A U) x * e (param A U) y :=
    points_mul (presheaf A) (representation A N e he) x y
  rw [nat, hmul, map_mul, ← nat, ← nat]

/-- Evaluate the represented family on the identity of its test. -/
private def evaluation : Evaluation A (group A N e he).toGrp where
  eval {T c} p := by
    letI : GrpObj N := (group A N e he).grp
    let d : (Over.mk c.left ⟶ N) ≃* families A (.id ρ) c :=
      { e c with map_mul' := mul A N e he c }
    exact (show families A (.id ρ) c →* _ from
      { toFun := fun y => y.val T (𝟙 T) (p.relabel (Category.id_comp c).symm)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }).comp d.toMonoidHom
  naturality {T U c b} g h p x χ := by
    change (e b (overParameter g h ≫ x)).val U (𝟙 U)
      ((p.restrict g h).relabel (Category.id_comp b).symm) _ = _
    rw [he]
    refine Eq.trans ?_ ((e c x).property.1 (𝟙 T) (p.relabel (Category.id_comp c).symm) g χ)
    exact DFunLike.congr_fun (value_congr (e c x)
      ((Category.id_comp g).trans (Category.comp_id g).symm) rfl rfl) _
  move {T c} p q x χ :=
    (e c x).property.2 (𝟙 T) (p.relabel (Category.id_comp c).symm) q χ

private theorem evaluation_family {T : Over S} (c : T ⟶ A.base.bundle) (x : Over.mk c.left ⟶ N) :
    (evaluation A N e he).family c x = e c x := by
  apply Subtype.ext
  funext U g p
  change (e (g ≫ c) (overParameter g rfl ≫ x)).val U (𝟙 U)
    (p.relabel (Category.id_comp (g ≫ c)).symm) = _
  rw [he]
  exact value_congr (e c x) (Category.id_comp g) rfl rfl

end FixedRepresentation

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* P.Aut} (A : ToralTwist f ρ a) (N : Over A.base.bundle.left)
    (ha : IsAffineHom N.hom) (hs : Smooth N.hom)
    (e : ∀ {T : Over S} (c : T ⟶ A.base.bundle), (Over.mk c.left ⟶ N) ≃ families A (.id ρ) c)
    (he : ∀ {T U : Over S} {c : T ⟶ A.base.bundle} {b : U ⟶ A.base.bundle}
      (g : U ⟶ T) (h : g ≫ c = b) (x : Over.mk c.left ⟶ N),
      e b (overParameter g h ≫ x) = familyRes g h (e c x))
    (hr : ∀ {E : Type v} [Group E] {Q : EtaleRightTorsor S E} {θ : E →* D}
      (δ : Q.ChangeOfGroup ρ θ) {T : Over S} (c : T ⟶ A.base.bundle),
        Function.Bijective (reframe δ c))

open FixedRepresentation in
/-- A smooth affine scheme representing the families in the original torsor
inherits their commutative group law. If changing torsors gives bijections,
its single evaluation represents the families in every auxiliary torsor. -/
def mkTwistedFixed : TwistedFixed A where
  group := group A N e he
  affine := ha
  smooth := hs
  evaluation := evaluation A N e he
  fixed := by
    intro E _ Q θ δ T c
    have h : ⇑((evaluation A N e he).inFrames δ c) = reframe δ c ∘ e c := by
      funext x
      exact congrArg (reframe δ c) (evaluation_family A N e he c x)
    rw [h]
    exact (hr δ c).comp (e c).bijective

/-- On the original torsor the evaluation recovers the given representing equivalence. -/
theorem mkTwistedFixed_family {T : Over S} (c : T ⟶ A.base.bundle) (x : Over.mk c.left ⟶ N) :
    (mkTwistedFixed A N ha hs e he hr).evaluation.family c x = e c x :=
  FixedRepresentation.evaluation_family A N e he c x

end Langlands.Ngo.Cameral
