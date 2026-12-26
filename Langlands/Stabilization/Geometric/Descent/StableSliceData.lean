import Langlands.Stabilization.Geometric.Descent.DescendantSlice
import Langlands.Stabilization.Geometric.Descent.StableAutomorphismProof
import Langlands.Stabilization.Geometric.Descent.StableOrbit
import Langlands.Stabilization.Geometric.Descent.JordanLabels
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof

/-! # The local Jordan orbit and the global sum on a stable slice -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {i : G.Index} {s : (G.component i).points} {l : H.Index} {E : GlobalDescendant q s H l}

/-- Data on a stable slice over a rational representative with prescribed
quasi-split component and quasi-split descendant. -/
structure StableSliceData (A : DistributionBasis χ S T) (e : A.ΔE)
    (E : GlobalDescendant q s H l) where
  ambient : IsQuasiSplit (G.component i).G
  descendant : IsQuasiSplit (H.component l).G
  semisimple : (G.component i).Semisimple s
  U : GeometricTests (E.character χ) S
  D : DistributionBasis (E.character χ) S U
  C : CoefficientFamilies.{u,v,w,r} D
  J : JordanSlice (E.localDescendant S) χ (E.character χ)
  localizes : E.Localizes J
  onSlice : e.2 ∈ J.StableLabels A e.1
  compatible : StableCompatible (E.localDescendant S) D
  R : J.GermTransport A D .stable
  basis : R.BasisOn (J.stableFamily A e.1)

namespace StableSliceData

variable (Y : StableSliceData.{u,v,w,r} A e E)

include Y in
theorem surjective : Function.Surjective (E.localDescendant S).stableProjection :=
  (E.localDescendant S).stableProjection_surjective stableAutomorphism Y.onSlice.2.1

/-- The local orbit determined by the stable ambient label. -/
def orbit : ↥(Set.range (Y.compatible.localOrbit Y.surjective)) :=
  (Y.R.stableLabelsEquiv Y.compatible Y.surjective Y.basis).symm ⟨e.2, Y.onSlice⟩

/-- One possible unipotent factor, before restricting the action to global components. -/
def coordinate : ↥Y.D.Δunip := Y.orbit.property.choose

theorem coordinate_orbit : Y.compatible.localOrbit Y.surjective Y.coordinate = Y.orbit.val :=
  Y.orbit.property.choose_spec

theorem jordan : A.endoscopic e = Y.R.stable Y.coordinate := by
  have ho : (⟨Y.compatible.localOrbit Y.surjective Y.coordinate, Set.mem_range_self _⟩ :
      ↥(Set.range (Y.compatible.localOrbit Y.surjective))) = Y.orbit := Subtype.ext Y.coordinate_orbit
  have he := Y.R.stableLabelsEquiv_apply Y.compatible Y.surjective Y.basis Y.coordinate
  rw [ho, orbit, Equiv.apply_symm_apply] at he
  exact he

theorem jordan_iff (a : ↥Y.D.Δunip) : A.endoscopic e = Y.R.stable a ↔ a ∈ Y.orbit.val := by
  rw [Y.jordan, eq_comm, Y.R.stable_eq_iff Y.compatible Y.surjective, Y.coordinate_orbit]

/-- The normalized orbit sum starting at the specified unipotent coordinate. -/
def valueAt (a : ↥Y.D.Δunip) : ℂ :=
  Y.compatible.normalizedOrbit Y.surjective (q.index i) (rationalPoints.map (q.map i) s)
    (q.quotientAt_eq S i s) Y.C ⟨l, Y.descendant⟩ a

theorem valueAt_eq {a b : ↥Y.D.Δunip}
    (ha : a ∈ Y.compatible.globalOrbit Y.surjective (q.index i) (rationalPoints.map (q.map i) s)
      (q.quotientAt_eq S i s) b) : Y.valueAt a = Y.valueAt b :=
  Y.compatible.normalizedOrbit_eq Y.surjective _ _ _ Y.C ⟨l, Y.descendant⟩ ha

theorem valueAt_of_simplyConnectedDerived (hsc : Q.toMultipleGroup.SimplyConnectedDerived)
    (a : ↥Y.D.Δunip) : Y.valueAt a = Y.C.bEll ⟨l, Y.descendant⟩ a.val := by
  apply Y.compatible.normalizedOrbit_of_connected
  have hs := Y.semisimple.map (D := Q.component (q.index i)) (q.map i)
  exact ((semisimpleCentralizer F _ (Q.component (q.index i)).reductive _
    (((Q.component (q.index i)).semisimple_iff _).mp hs)).2 (hsc _)).connectedSpace

end StableSliceData

end Langlands.Stabilization.Geometric.Descent
