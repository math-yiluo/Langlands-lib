import Langlands.Stabilization.Geometric.Descent.StableSum
import Langlands.Stabilization.Geometric.Descent.IdentityDescent
import Langlands.Stabilization.Geometric.Descent.RationalOrbitSum

/-! # Stable descent with unique unipotent coordinate -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

section Slice

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {i : G.Index} {s : (G.component i).points} {l : H.Index} {E : GlobalDescendant q s H l}
    (Y : StableSliceData.{u,v,w,r} A e E)

/-- Connectedness of the global full centralizer also removes the local ambiguity. -/
theorem StableSliceData.coordinate_unique
    (hc : ConnectedSpace (fullCentralizer (Q.component (q.index i)).reductive
      (rationalPoints.map (q.map i) s)).group.X.left)
    (a : ↥Y.D.Δunip) (ha : a ∈ Y.orbit.val) : a = Y.coordinate := by
  have hs := subsingleton_localStableComponents (y := q.quotientAt S i s)
    (connected_localCentralizer (q.index i) _ _ (q.quotientAt_eq S i s) hc)
  rw [← Y.coordinate_orbit] at ha
  obtain ⟨g, rfl⟩ := ha
  change Y.compatible.action Y.surjective g Y.coordinate = Y.coordinate
  rw [hs.elim g 1, map_one]
  rfl

theorem StableSliceData.coordinate_iff (hsc : Q.toMultipleGroup.SimplyConnectedDerived)
    (a : ↥Y.D.Δunip) : A.endoscopic e = Y.R.stable a ↔ a = Y.coordinate := by
  refine ⟨fun ha => Y.coordinate_unique ?_ a ((Y.jordan_iff a).mp ha), ?_⟩
  · have hs := Y.semisimple.map (D := Q.component (q.index i)) (q.map i)
    exact ((semisimpleCentralizer F _ (Q.component (q.index i)).reductive _
      (((Q.component (q.index i)).semisimple_iff _).mp hs)).2 (hsc _)).connectedSpace
  · rintro rfl
    exact Y.jordan

end Slice

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {P : CoefficientSystem.{0,v,w,r} F} {X : P.Resolved}
    {S : Finset (Place F)}

namespace StableSum

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {C : CoefficientFamilies.{0,v,w,r} A} {B : StableBase A e} (Z : StableSum X C B)

/-- Weighted coefficient at the coordinate recovered directly from the label. -/
def singleSummand (d : B.Fibre) : ℂ :=
  if h : (Z.rep d).indicator ≠ 0 then
    let Y := Z.term d h
    Y.weight Z.choice * Y.slice.C.bEll ⟨Y.l, Y.slice.descendant⟩ Y.slice.coordinate.val
  else 0

theorem summand_eq_singleSummand (hsc : Q.toMultipleGroup.SimplyConnectedDerived) :
    Z.summand = Z.singleSummand := by
  funext d
  unfold summand singleSummand
  split_ifs with hd
  · let Y := Z.term d hd
    have he := (Y.slice.coordinate_iff hsc Y.a).mp Y.decomposition
    rw [Y.inner_of_simplyConnectedDerived hsc, he]
  · rfl

theorem single_iff (hsc : Q.toMultipleGroup.SimplyConnectedDerived) :
    Z.Formula ↔ C.bEll ⟨B.i, B.ambient⟩ e = ∑ᶠ d, Z.singleSummand d := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have : Subsingleton B.Fibre := stableFibre_subsingleton semisimpleCentralizer ⟨_, T.arch w⟩ hsc
  rw [Formula, value, Z.summand_eq_singleSummand hsc]
  exact and_iff_right (Set.toFinite _)

end StableSum

namespace TrivialQuotient

variable {χ : (globalExtension G).globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {C : CoefficientFamilies.{0,v,w,r} A}
    {B : StableBase (q := globalExtension G) A e} (Z : StableSum X C B)

/-- Formula (1.9) on the identity extension with the global stable lift fibre. -/
def SingleStable : Prop :=
  C.bEll ⟨B.i, B.ambient⟩ e = ∑ᶠ d : StableFibre G S B.i B.x, Z.singleSummand d

theorem singleStable_iff (hsc : G.toMultipleGroup.SimplyConnectedDerived) :
    SingleStable Z ↔ Z.Formula := (Z.single_iff hsc).symm

end TrivialQuotient

end Langlands.Stabilization.Geometric.Descent
