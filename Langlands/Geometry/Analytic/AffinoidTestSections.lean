import Langlands.Geometry.Analytic.FieldChangingTopChartPullbacks

/-! # Sections with compatible pullback to affinoid test spaces -/

noncomputable section

open CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

open TopChartPresentation

/-- A pullback of a function to a greatest-chart analytic test space. -/
structure AffinoidTest (X : SpaceOverField.{u, v}) where
  groundField : CompleteUltrametricField.{u}
  presentation : TopChartPresentation.{u, max u v, max u v} groundField
  map : presentation.overField ⟶ X

namespace AffinoidTest

variable {X : SpaceOverField.{u, v}}

/-- Composable test maps with the prescribed greatest-chart sources. -/
abbrev Hom (P Q : AffinoidTest X) :=
  {f : P.presentation.overField ⟶ Q.presentation.overField // f ≫ Q.map = P.map}

end AffinoidTest

/-- The actual subring of families on affinoid test spaces compatible
with full bounded pullback along every map of tests. -/
def affinoidTestSectionSubring (X : SpaceOverField.{u, v}) :
    Subring (∀ P : AffinoidTest X, P.presentation.topAlgebra) where
  carrier := {s | ∀ (P Q : AffinoidTest X) (f : P.Hom Q),
    P.presentation.fieldChangingPullback Q.presentation f.val (s Q) = s P}
  one_mem' := fun _ _ f => map_one _
  mul_mem' {s t} hs ht P Q f := by
    change P.presentation.fieldChangingPullback Q.presentation f.val (s Q * t Q) = s P * t P
    rw [map_mul, hs P Q f, ht P Q f]
  zero_mem' := fun _ _ f => map_zero _
  add_mem' {s t} hs ht P Q f := by
    change P.presentation.fieldChangingPullback Q.presentation f.val (s Q + t Q) = s P + t P
    rw [map_add, hs P Q f, ht P Q f]
  neg_mem' {s} hs P Q f := by
    change P.presentation.fieldChangingPullback Q.presentation f.val (-s Q) = -s P
    rw [map_neg, hs P Q f]

/-- Sections on a varying-field space, given as compatible values on all
affinoid tests with their original algebras. -/
abbrev AffinoidTestSections (X : SpaceOverField.{u, v}) := affinoidTestSectionSubring X

namespace AffinoidTestSections

variable {X Y Z : SpaceOverField.{u, v}}

/-- Evaluate a section on the full affinoid algebra of a test map. -/
def eval (P : AffinoidTest X) : AffinoidTestSections X →+* P.presentation.topAlgebra where
  toFun s := s.val P
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem eval_comp (P Q : AffinoidTest X) (f : P.Hom Q) (s : AffinoidTestSections X) :
    P.presentation.fieldChangingPullback Q.presentation f.val (eval Q s) = eval P s :=
  s.property P Q f

private def postcomp (P : AffinoidTest X) (f : X ⟶ Y) : AffinoidTest Y :=
  ⟨P.groundField, P.presentation, P.map ≫ f⟩

/-- Pull back along the analytic arrow by postcomposing each test. -/
def pullback (f : X ⟶ Y) : AffinoidTestSections Y →+* AffinoidTestSections X where
  toFun s :=
    ⟨fun P => eval (postcomp P f) s, fun P Q a =>
      eval_comp (postcomp P f) (postcomp Q f)
        ⟨a.val, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) a.property)⟩ s⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem eval_pullback (s : AffinoidTestSections Y) (P : AffinoidTest X) (f : X ⟶ Y) :
    eval P (pullback f s) = eval ⟨P.groundField, P.presentation, P.map ≫ f⟩ s :=
  rfl

theorem pullback_id : pullback (𝟙 X) = RingHom.id (AffinoidTestSections X) := by
  ext s : 1
  apply Subtype.ext
  funext P
  change eval (postcomp P (𝟙 X)) s = eval P s
  let value (f : P.presentation.overField ⟶ X) : P.presentation.topAlgebra :=
    s.val ⟨P.groundField, P.presentation, f⟩
  exact congrArg value (Category.comp_id P.map)

theorem pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) = (pullback f).comp (pullback g) := by
  ext s : 1
  apply Subtype.ext
  funext P
  change eval (postcomp P (f ≫ g)) s = eval (postcomp (postcomp P f) g) s
  let value (k : P.presentation.overField ⟶ Z) : P.presentation.topAlgebra :=
    s.val ⟨P.groundField, P.presentation, k⟩
  exact congrArg value (Category.assoc P.map f g).symm

variable {K : CompleteUltrametricField.{u}} (P : TopChartPresentation.{u, max u v, max u v} K)

/-- Every element of a greatest chart defines a section on its analytic space
by the actual bounded pullback to each test space. -/
def ofTopAlgebra : P.topAlgebra →+* AffinoidTestSections P.overField where
  toFun s := ⟨fun Q => Q.presentation.fieldChangingPullback P Q.map s, fun Q R f => by
    change ((Q.presentation.fieldChangingPullback R.presentation f.val).comp
      (R.presentation.fieldChangingPullback P R.map)) s =
      Q.presentation.fieldChangingPullback P Q.map s
    exact (congrArg (fun k : BoundedRingHom P.topAlgebra Q.presentation.topAlgebra => k s)
      (fieldChangingPullback_comp Q.presentation R.presentation P f.val R.map).symm).trans
        (congrArg (fun k : Q.presentation.overField ⟶ P.overField =>
          Q.presentation.fieldChangingPullback P k s) f.property)⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem pullback_ofTopAlgebra {L : CompleteUltrametricField.{u}}
    (Q : TopChartPresentation.{u, max u v, max u v} L) (f : Q.overField ⟶ P.overField)
    (b : P.topAlgebra) :
    pullback f (ofTopAlgebra P b) = ofTopAlgebra Q (Q.fieldChangingPullback P f b) := by
  apply Subtype.ext
  funext T
  exact congrArg (fun k : BoundedRingHom P.topAlgebra T.presentation.topAlgebra => k b)
    (fieldChangingPullback_comp T.presentation Q P T.map f)

/-- The whole greatest chart detects and constructs all sections on an
affinoid test space. -/
def topAlgebraEquiv : AffinoidTestSections P.overField ≃+* P.topAlgebra := by
  let T : AffinoidTest P.overField := ⟨K, P, 𝟙 _⟩
  refine { eval T with
    invFun := ofTopAlgebra P
    left_inv := fun s => Subtype.ext (funext fun Q => ?_)
    right_inv := fun s => ?_ }
  · exact s.property Q T ⟨Q.map, Category.comp_id _⟩
  · change P.fieldChangingPullback P (𝟙 _) s = s
    rw [fieldChangingPullback_id]
    rfl

end AffinoidTestSections

end Langlands.Analytic.SpaceOverField
