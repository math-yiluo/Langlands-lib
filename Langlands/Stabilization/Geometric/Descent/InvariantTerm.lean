import Langlands.Stabilization.Geometric.Descent.GlobalDescendant
import Langlands.Stabilization.Geometric.Descent.InvariantRow

/-! # The descendant coefficient attached to an ambient invariant label -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}

/-- Choices at one semisimple class for invariant descent. The unipotent
coordinate will be recovered from the ambient basis index. -/
structure InvariantTerm (A : DistributionBasis χ S T) (e : A.Γ) where
  i : G.Index
  s : (G.component i).points
  semisimple : (G.component i).Semisimple s
  H : GlobalKGroup F
  l : H.Index
  E : GlobalDescendant q s H l
  Z : GlobalCentralTorus H
  character : Z.Character
  U : GeometricTests character S
  D : DistributionBasis character S U
  C : CoefficientFamilies.{u,v,w,r} D
  d : LocalDescendant q (q.quotientAt S i s) (H.indices S l)
  J : JordanSlice d χ character
  localizes : E.Localizes J
  lift : J.s.val = G.rationalAt S i s
  onSlice : e.2 ∈ J.OrdinaryLabels A e.1
  compatible : ConjugationCompatible (d.testValues U) (D.invariantUnipAt (H.indices S l))
  R : J.GermTransport A D .ordinary
  basis : R.BasisOn (J.ordinaryFamily A e.1)

namespace InvariantTerm

variable (X : InvariantTerm.{u,v,w,r} A e)

def image : (Q.component (q.index X.i)).points := rationalPoints.map (q.map X.i) X.s

/-- The actual rational class, including the localization constraint. -/
def fibre : RationalFibre q (A.semisimple e) := by
  refine ⟨⟨q.index X.i, RationalSS.ofPoint X.image (X.semisimple.map (q.map X.i))⟩, ?_⟩
  have he : quotientClass q (A.semisimple e) =
      ⟨q.indicesAt S (G.indices S X.i), ConjClasses.mk (q.quotientAt S X.i X.s)⟩ :=
    X.J.ordinary_quotientClass A e.1 ⟨e.2, X.onSlice⟩
  rw [he]
  exact congrArg (fun a : Q.Points S =>
    (⟨a.1, ConjClasses.mk a.2⟩ : LocalComponentClasses Q S)) (q.quotientAt_eq S X.i X.s).symm

/-- Invert the ordinary Jordan correspondence on the given label. -/
def orbit : ↥(Set.range (X.d.invariantOrbit X.D)) :=
  (X.R.ordinaryLabelsEquiv X.compatible X.basis).symm ⟨e.2, X.onSlice⟩

def coordinate : ↥(X.D.ΓunipAt (X.H.indices S X.l)) := X.orbit.property.choose

theorem coordinate_orbit : X.d.invariantOrbit X.D X.coordinate = X.orbit.val :=
  X.orbit.property.choose_spec

theorem jordan : A.invariant e = X.R.ordinary X.coordinate := by
  have ho : (⟨X.d.invariantOrbit X.D X.coordinate, Set.mem_range_self _⟩ :
      ↥(Set.range (X.d.invariantOrbit X.D))) = X.orbit := Subtype.ext X.coordinate_orbit
  have he := X.R.ordinaryLabelsEquiv_apply X.compatible X.basis X.coordinate
  rw [ho, orbit, Equiv.apply_symm_apply] at he
  exact he

/-- The inner sum of (1.4), including the rational component denominator. -/
def value : ℂ :=
  X.d.normalizedRationalOrbit (q.index X.i) X.image X.compatible X.C.aEll X.coordinate

theorem value_eq (a : ↥(X.D.ΓunipAt (X.H.indices S X.l))) (ha : A.invariant e = X.R.ordinary a) :
    X.value = X.d.normalizedRationalOrbit (q.index X.i) X.image X.compatible X.C.aEll a := by
  exact X.d.normalizedRationalOrbit_eq _ _ X.compatible X.C.aEll
    ((X.R.ordinary_eq_iff X.compatible _ _).mp (X.jordan.symm.trans ha))

theorem value_of_connected
    (hc : ConnectedSpace (fullCentralizer (Q.component (q.index X.i)).reductive X.image).group.X.left)
    (a : ↥(X.D.ΓunipAt (X.H.indices S X.l))) (ha : A.invariant e = X.R.ordinary a) :
    X.value = X.C.aEll a.val := by
  rw [X.value_eq a ha]
  exact X.d.normalizedRationalOrbit_of_connected _ _ X.compatible
    (q.quotientAt_eq S X.i X.s) hc _ a

end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
