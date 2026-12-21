import Langlands.Algebra.AdjointCentralizerBaseChange
import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.PointRigidity
import Langlands.GroupScheme.Lie.AdjointDifferentialBaseChange
import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.Stabilization.Geometric.Descent.CentralTranslation

/-! # Rational semisimple classes in the components of a multiple group -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {F : Type u} [Field F] [CharZero F] {G Q : MultipleGroup F}

/-- In characteristic zero the geometric condition in the orbital basis is
precisely the rational condition on matrix operators. -/
theorem Component.semisimple_iff (C : Component F) (x : C.points) :
    C.Semisimple x ↔ SemisimplePoint.IsSemisimple x := by
  unfold Semisimple SemisimplePoint.IsSemisimple
  refine forall_congr' fun n => forall_congr' fun ρ => ?_
  let M := (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F)
  let K := AlgebraicClosure F
  let e := Lie.coordinateTensorEquiv (k := F) (K := K) n
  have he : Module.End.IsSemisimple (M.toLin'.baseChange K) ↔
      Lie.IsGeometricallySemisimpleMatrix M :=
    e.isSemisimple_iff _ _ (LinearMap.ext fun v => Lie.coordinateTensorEquiv_baseChange M v)
  exact he.symm.trans ⟨Algebra.isSemisimple_of_baseChange M.toLin',
    Algebra.isSemisimple_baseChange M.toLin'⟩

theorem Component.Semisimple.map {C D : Component F} {x : C.points} (hx : C.Semisimple x)
    (f : C.G ⟶ D.G) : D.Semisimple (rationalPoints.map f x) :=
  (D.semisimple_iff _).mpr (SemisimplePoint.map ((C.semisimple_iff _).mp hx) f)

theorem Component.Semisimple.of_isConj {C : Component F} {x y : C.points}
    (hx : C.Semisimple x) (h : IsConj x y) : C.Semisimple y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (C.semisimple_iff _).mpr (SemisimplePoint.conj ((C.semisimple_iff _).mp hx) g)

/-- Simple connectedness of the derived group in all components. -/
def MultipleGroup.SimplyConnectedDerived (G : MultipleGroup F) : Prop :=
  ∀ j, HasSimplyConnectedDerivedGroup (G.component j).G

/-- The actual central quotient on a component. -/
theorem CentralExtension.componentQuotient (q : CentralExtension G Q) (j : G.Index) :
    Descent.CentralQuotient (q.kernel.embed j) (q.map j) :=
  ⟨q.kernel.induced, q.kernel.closed j, q.kernel.central j, q.quotient j,
    (G.component j).reductive, (Q.component (q.index j)).reductive⟩

theorem CentralExtension.componentZExtension (q : CentralExtension G Q)
    (h : G.SimplyConnectedDerived) (j : G.Index) :
    IsZExtension (q.kernel.embed j) (q.map j) :=
  ⟨q.kernel.induced, q.kernel.closed j, q.kernel.central j, q.quotient j,
    (G.component j).reductive, (Q.component (q.index j)).reductive, h j⟩

namespace Descent

/-- Semisimple rational conjugacy classes in a single component. -/
def RationalSS (C : Component F) :=
  {c : ConjClasses C.points // ∃ x : C.points, C.Semisimple x ∧ ConjClasses.mk x = c}

namespace RationalSS

variable {C D : Component F}

/-- The class of a section. -/
def ofPoint (x : C.points) (hx : C.Semisimple x) : RationalSS C :=
  ⟨ConjClasses.mk x, x, hx, rfl⟩

/-- A representative for computations involving its centralizer. -/
def rep (c : RationalSS C) : C.points := c.property.choose

theorem semisimple (c : RationalSS C) : C.Semisimple c.rep := c.property.choose_spec.1

@[simp] theorem mk_rep (c : RationalSS C) : ConjClasses.mk c.rep = c.val :=
  c.property.choose_spec.2

theorem eq_iff (c d : RationalSS C) : c = d ↔ IsConj c.rep d.rep := by
  rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_rep, mk_rep]
  exact Subtype.ext_iff

/-- A morphism of the groups underlying two components carries a class to a class. -/
def map (f : C.G ⟶ D.G) (c : RationalSS C) : RationalSS D :=
  ⟨ConjClasses.map (rationalPoints.map f) c.val, rationalPoints.map f c.rep,
    c.semisimple.map f, by rw [← c.mk_rep]; rfl⟩

theorem map_eq_iff (f : C.G ⟶ D.G) (c d : RationalSS C) :
    map (D := D) f c = map (D := D) f d ↔
      IsConj (rationalPoints.map f c.rep) (rationalPoints.map f d.rep) := by
  rw [← ConjClasses.mk_eq_mk_iff_isConj]
  change Subtype.mk _ _ = Subtype.mk _ _ ↔ _
  rw [Subtype.ext_iff]
  simp only [← mk_rep c, ← mk_rep d]
  exact Iff.rfl

theorem map_eq_iff_translate (q : CentralExtension G Q) (j : G.Index)
    (c d : RationalSS (G.component j)) :
    map (D := Q.component (q.index j)) (q.map j) c = map (D := Q.component (q.index j)) (q.map j) d ↔
      ∃ z : rationalPoints q.kernel.Z.toGrp,
        IsConj c.rep (rationalPoints.map (q.kernel.embed j) z * d.rep) :=
  (map_eq_iff _ c d).trans ((q.componentQuotient j).same_class_iff _ _)

end RationalSS

/-- The component tag is part of a rational class. -/
abbrev RationalClasses (G : MultipleGroup F) := Σ j, RationalSS (G.component j)

end Descent

end Field

namespace Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

/-- Localize the rational class without choosing a representative. -/
def localizeClass (G : GlobalKGroup F) (S : Finset (Place F)) (j : G.Index)
    (c : RationalSS (G.component j)) : ConjClasses (G.ComponentPoints S (G.indices S j)) :=
  ConjClasses.map (G.rationalAt S j) c.val

theorem localizeClass_eq_iff (S : Finset (Place F)) (j : G.Index)
    (c : RationalSS (G.component j)) (s : G.ComponentPoints S (G.indices S j)) :
    localizeClass G S j c = ConjClasses.mk s ↔ IsConj (G.rationalAt S j c.rep) s := by
  rw [localizeClass, ← c.mk_rep]
  exact ConjClasses.mk_eq_mk_iff_isConj

end Descent

end Langlands.Stabilization.Geometric
