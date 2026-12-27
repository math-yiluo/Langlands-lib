import Langlands.Stabilization.Geometric.Descent.FixedSystem
import Langlands.Stabilization.Geometric.Descent.NeutralGermLabels

/-! # Unipotent coordinates on a slice with inner conjugation -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {K : ∀ i, Levels (G.component i).G}

theorem RationalFibre.BoundedRep.components {c : χ.SS S} {d : RationalFibre q c}
    (p : RationalFibre.BoundedRep K d) (hsc : Q.toMultipleGroup.SimplyConnectedDerived) :
    Subsingleton (LocalRationalComponents (q.quotientAt S p.i p.s)) := by
  let x := rationalPoints.map (q.map p.i) p.s
  have hs := p.semisimple.map (D := Q.component (q.index p.i)) (q.map p.i)
  have hc := ((semisimpleCentralizer F _ (Q.component (q.index p.i)).reductive x
    (((Q.component (q.index p.i)).semisimple_iff _).mp hs)).2 (hsc _)).connectedSpace
  exact subsingleton_localRationalComponents (connected_localCentralizer (q.index p.i) x _
    (q.quotientAt_eq S p.i p.s) hc)

variable {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

/-- Data from the resolved system and ordinary regular germs. Test closure is
only required on the distinguished component of the descendant. -/
structure InnerSlice (X : P.Resolved) (p : RationalFibre.BoundedRep K d) where
  H : GlobalKGroup F
  l : H.Index
  E : GlobalDescendant q p.s H l
  U : GeometricTests (E.character χ) S
  D : DistributionBasis (E.character χ) S U
  C : CoefficientFamilies.{u,v,w,r} D
  mem : (⟨H, E.center, E.character χ, S, U, D, C⟩ : CoefficientCase F) ∈ X.cases
  closed : InnerClosedAt U (H.indices S l)
  R : (p.descendantSlice T.arch E).GermTransport A D .ordinary
  basis : R.BasisOn ((p.descendantSlice T.arch E).ordinaryFamily A e.1)

namespace InnerSlice

variable (Y : InnerSlice X p) (hsc : Q.toMultipleGroup.SimplyConnectedDerived)

def toSystemSlice : SystemSlice X T.arch p where
  H := Y.H
  l := Y.l
  E := Y.E
  data := {
    U := Y.U
    D := Y.D
    C := Y.C
    compatible := (Y.R.compatible_iff_of_subsingleton (p.components hsc)).mpr Y.closed
    R := Y.R
    basis := Y.basis }
  mem := Y.mem

/-- Invert the Jordan map directly on unipotent labels. -/
def coordinate : ↥(Y.D.ΓunipAt (Y.H.indices S Y.l)) :=
  (Y.R.neutralLabels (p.components hsc) Y.basis).symm
    ⟨e.2, p.mem_ordinaryLabels T.arch (p.descendantSlice T.arch Y.E)⟩

theorem jordan : A.invariant e = Y.R.ordinary (Y.coordinate hsc) := by
  rw [← Y.R.neutralLabels_apply (p.components hsc) Y.basis, coordinate, Equiv.apply_symm_apply]
  rfl

theorem coordinate_iff (a : ↥(Y.D.ΓunipAt (Y.H.indices S Y.l))) :
    Y.coordinate hsc = a ↔ A.invariant e = Y.R.ordinary a := by
  rw [Y.jordan hsc, (Y.R.injective_of_subsingleton (p.components hsc)).eq_iff]

theorem term_coordinate : (Y.toSystemSlice hsc).data.term.coordinate = Y.coordinate hsc :=
  ((Y.coordinate_iff hsc _).mpr (Y.toSystemSlice hsc).data.term.jordan).symm

/-- The arithmetic inputs for the raw comparison at this bounded lift. -/
def Compares (B : X.RawFamilies) (hK : HyperspecialOutside S (K p.i))
    (f : RawInvariant χ S) : Prop :=
  Y.H.FiniteLocalUnipotent ∧
    (Y.toSystemSlice hsc).data.term.OrdinaryDescent K T.arch hK p.bounded f (B.a Y.mem)

end InnerSlice
end Langlands.Stabilization.Geometric.Descent
