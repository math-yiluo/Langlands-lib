import Langlands.Ngo.Hitchin.FramePresentation

/-! # Universality of a framed torsor under base change and comparison -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor.ArrowDescent
open Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin.MarkedTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {B S S' S'' : Scheme.{u}} (D : MarkedTests B S) {U : Over B}
  (P : D.Framed U) (T : Over B)

/-- View the same family on tests over a chosen parameter scheme. -/
def changeBase : MarkedTests T.left S where
  G := D.G
  L := Over.map T.hom ⋙ D.L
  m V := D.m ((Over.map T.hom).obj V)
  natural f := D.natural ((Over.map T.hom).map f)

/-- Restrict the family on the universal parameter along the projection
from its base change. -/
def pullFamily : (D.changeBase T).Framed ((Over.pullback T.hom).obj U) :=
  D.restrict ((Over.mapPullbackAdj T.hom).counit.app U) P

/-- The classifying map after base change is the adjoint of the original
classifying map. -/
theorem universal_changeBase (h : D.Universal P) :
    (D.changeBase T).Universal (D.pullFamily P T) := by
  refine ⟨fun V => h.thin ((Over.map T.hom).obj V), ?_⟩
  intro V R
  let W := (Over.map T.hom).obj V
  let e := (Over.mapPullbackAdj T.hom).homEquiv V U
  let p := (Over.mapPullbackAdj T.hom).counit.app U
  have cmp (g : V ⟶ (Over.pullback T.hom).obj U) :
      (D.changeBase T).restrict g (D.pullFamily P T) ⟶ D.restrict (e.symm g) P := by
    let a := (Over.map T.hom).map g
    have w : a ≫ p = e.symm g := rfl
    exact ⟨lower (FppfTorsor.ArrowDescent.compare D.F a p (e.symm g) w (D.forget P)),
      D.preserves_compare a p (e.symm g) w P⟩
  obtain ⟨t, ⟨i⟩, ht⟩ := h.classifies (Y := W) R
  refine ⟨e t, ?_, ?_⟩
  · have c := cmp (e t)
    rw [e.symm_apply_apply] at c
    exact ⟨c ≫ i⟩
  · rintro g ⟨j⟩
    exact e.symm_apply_eq.mp (ht (e.symm g) ⟨Groupoid.inv (cmp g) ≫ j⟩)

/-- Comparison on framed fibres. Universality only uses the existence of
restriction comparisons for individual objects. -/
structure Comparison (E : MarkedTests B S') where
  functor (V : Over B) : D.Framed V ⥤ E.Framed V
  equiv (V : Over B) : (functor V).IsEquivalence
  compat {V W : Over B} (g : V ⟶ W) (R : D.Framed W) :
    Nonempty ((functor V).obj (D.restrict g R) ⟶ E.restrict g ((functor W).obj R))

namespace Comparison
variable {D} {E : MarkedTests B S'} {F : MarkedTests B S''} (C : D.Comparison E)

/-- Compose comparisons without making a choice of comparison arrows. -/
def trans (K : E.Comparison F) : D.Comparison F where
  functor V := C.functor V ⋙ K.functor V
  equiv V := by have := C.equiv V; have := K.equiv V; infer_instance
  compat g R := (C.compat g R).elim fun i => (K.compat g _).elim fun j =>
    ⟨(K.functor _).map i ≫ j⟩

include C in
/-- An equivalent model of the framed objects has a universal family over
the very same scheme. -/
theorem universal {Q : E.Framed U} (h : E.Universal Q) : ∃ R : D.Framed U, D.Universal R := by
  have := C.equiv U
  let R := (C.functor U).objPreimage Q
  let i : (C.functor U).obj R ≅ Q := (C.functor U).objObjPreimageIso Q
  refine ⟨R, ?_, ?_⟩
  · intro V A B
    have := C.equiv V
    exact ⟨fun f g => (C.functor V).map_injective ((h.thin V _ _).elim _ _)⟩
  intro V A
  have := C.equiv V
  have cmp (g : V ⟶ U) : Nonempty ((C.functor V).obj (D.restrict g R) ⟶ E.restrict g Q) := by
    obtain ⟨u⟩ := C.compat g R
    exact ⟨u ≫ (FramedTorsor.restrict E.G (A := Over.mk (E.m V)) (B := Over.mk (E.m U))
      (E.L.map g) g.left (E.natural g)).map i.hom⟩
  obtain ⟨t, ⟨d⟩, ht⟩ := h.classifies ((C.functor V).obj A)
  refine ⟨t, ⟨(C.functor V).preimage ((cmp t).some ≫ d)⟩, ?_⟩
  rintro g ⟨j⟩
  exact ht g ⟨Groupoid.inv (cmp g).some ≫ (C.functor V).map j⟩

end Comparison
end Langlands.Ngo.Hitchin.MarkedTests
