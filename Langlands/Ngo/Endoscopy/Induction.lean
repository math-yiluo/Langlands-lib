import Langlands.Ngo.EtaleTwist

/-! # Change of structure group for étale right torsors -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo.EtaleRightTorsor

universe u v

variable {X X' : Scheme.{u}} {D E F : Type v} [Group D] [Group E] [Group F]

/-- A change of structure group is exhibited by an equivariant map to the
new torsor. Equivariance is required for all locally constant functions. -/
@[ext] structure ChangeOfGroup (P : EtaleRightTorsor X D) (Q : EtaleRightTorsor X E)
    (f : D →* E) where
  map : P.F ⟶ Q.F
  map_act {T : Over X} (p : P.F.obj (op T)) (d : LocallyConstant T.left D) :
    map.app (op T) (P.act p d) = Q.act (map.app (op T) p) (LocallyConstant.map f d)

variable {P : EtaleRightTorsor X D} {Q : EtaleRightTorsor X E} {R : EtaleRightTorsor X F}
  {f : D →* E} {g : E →* F}

namespace ChangeOfGroup

/-- The same frames exhibit induction along the identity. -/
def id (P : EtaleRightTorsor X D) : ChangeOfGroup P P (MonoidHom.id _) where
  map := 𝟙 _
  map_act _ _ := rfl

/-- Successive changes use the composite homomorphism. -/
def comp (b : ChangeOfGroup Q R g) (a : ChangeOfGroup P Q f) :
    ChangeOfGroup P R (g.comp f) where
  map := a.map ≫ b.map
  map_act p d := by
    simp only [NatTrans.comp_app, types_comp_apply, a.map_act, b.map_act]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the torsors and the map preserves equivariance. -/
def pullback (a : ChangeOfGroup P Q f) (h : X' ⟶ X) :
    ChangeOfGroup (P.pullback h) (Q.pullback h) f where
  map := Functor.whiskerLeft (Over.map h).op a.map
  map_act {T} := a.map_act (T := (Over.map h).obj T)

/-- Once a frame exists over a test scheme, translation of its image gives
all target sections, each exactly once. -/
theorem existsUnique_translate (a : ChangeOfGroup P Q f) {T : Over X}
    (p : P.F.obj (op T)) (q : Q.F.obj (op T)) :
    ∃! e : LocallyConstant T.left E, Q.act (a.map.app (op T) p) e = q :=
  Q.simply_transitive _ _

/-- Changing the initial frame changes the coordinate by inverse left translation. -/
theorem change_frame (a : ChangeOfGroup P Q f) {T : Over X}
    (p : P.F.obj (op T)) (d : LocallyConstant T.left D) (e : LocallyConstant T.left E) :
    Q.act (a.map.app (op T) (P.act p d)) ((LocallyConstant.map f d)⁻¹ * e) =
      Q.act (a.map.app (op T) p) e := by
  rw [a.map_act, Q.act_mul, mul_inv_cancel_left]

end ChangeOfGroup

/-- Existence and universal property of the induced torsor. Any two
exhibitions are uniquely isomorphic compatibly with their frame maps. -/
def InductionStatement : Prop :=
  ∀ {X : Scheme.{u}} {D E : Type v} [Group D] [Group E]
    (P : EtaleRightTorsor X D) (f : D →* E),
    (∃ Q : EtaleRightTorsor X E, Nonempty (ChangeOfGroup P Q f)) ∧
    ∀ (Q : EtaleRightTorsor X E) (a : ChangeOfGroup P Q f)
      {F : Type v} [Group F] (R : EtaleRightTorsor X F) (g : E →* F)
      (b : ChangeOfGroup P R (g.comp f)),
      ∃! c : ChangeOfGroup Q R g, a.map ≫ c.map = b.map

namespace ChangeOfGroup

variable (ind : InductionStatement.{u,v}) {Q' : EtaleRightTorsor X E}
  (a : ChangeOfGroup P Q f) (b : ChangeOfGroup P Q' f)

/-- The equivariant comparison map of two inductions of the same torsor. -/
def compare : ChangeOfGroup Q Q' (MonoidHom.id _) :=
  ((ind P f).2 Q a Q' (MonoidHom.id E) b).choose

theorem map_compare : a.map ≫ (compare ind a b).map = b.map :=
  ((ind P f).2 Q a Q' (MonoidHom.id E) b).choose_spec.1

theorem compare_inv : (compare ind a b).map ≫ (compare ind b a).map = 𝟙 _ := by
  have h := (ind P f).2 Q a Q (MonoidHom.id E) a
  have eq : ((compare ind b a).comp (compare ind a b) : ChangeOfGroup Q Q (MonoidHom.id E)) =
      id Q := by
    apply h.unique _ (Category.comp_id _)
    change a.map ≫ (compare ind a b).map ≫ (compare ind b a).map = _
    rw [← Category.assoc, map_compare, map_compare]
  exact congrArg ChangeOfGroup.map eq

/-- The identification of the induced torsors as presheaves of frames. -/
def comparison : Q.F ≅ Q'.F where
  hom := (compare ind a b).map
  inv := (compare ind b a).map
  hom_inv_id := compare_inv ind a b
  inv_hom_id := compare_inv ind b a

end ChangeOfGroup

end Langlands.Ngo.EtaleRightTorsor
