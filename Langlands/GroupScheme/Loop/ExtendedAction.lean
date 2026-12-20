import Langlands.GroupScheme.Loop.ActionScalars

/-! # Local Picard actions over extensions of the ground field -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.Ngo.Local
universe u

namespace Langlands.GroupScheme.Loop.DiscScalars

open ActionStabilizer

variable {k kv : Type u} [Field k] [Field kv] [Algebra k kv]
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries kv)))}
  {V C : Over (Spec (CommRingCat.of (PowerSeries kv)))}
  {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}
  (q : SectionSymmetry b χ ε U) (x : Over.mk (𝟙 _) ⟶ C)
  (k' : Type u) [Field k'] [Algebra k k']

/-- The original parameter pulled back to the extended disc. -/
def baseParameter : Over.mk (discExtensionMap k kv k') ⟶ C :=
  (Over.homMk (discExtensionMap k kv k') (Category.comp_id _) :
    Over.mk (discExtensionMap k kv k') ⟶ Over.mk (𝟙 _)) ≫ x

variable {k'} (d : Over.mk (discExtensionMap k kv k') ⟶ C)

/-- Evaluate the local action at an extended parameter on the test algebras
with the tensor product coefficient ring. -/
abbrev extendedAction :=
  (q.action (k := CommRingCat.of (kv ⊗[k] k')) (probe k kv k' ≫ d)).whisker (tests k kv k')

/-- At the pulled-back parameter this is the base change of the original
Weil-restricted action. -/
def baseIso (ho : Set.range (sectionOrbit b ε).left ⊆ U)
    (hd : d.left = discExtensionMap k kv k' ≫ x.left) :
    Picard.ActionIso (extendedAction q d)
      ((q.action (k := CommRingCat.of kv) x).whisker (oldTests k kv k')) := by
  have h : coeff kv (kv ⊗[k] k') ≫ 𝟙 _ = coeff kv (kv ⊗[k] k') := Category.comp_id _
  have ha : coeff kv (kv ⊗[k] k') ≫ x.left = (probe k kv k' ≫ d).left := by
    rw [Over.comp_left, hd, ← Category.assoc]
    exact congrArg (· ≫ x.left) (Over.w (probe k kv k')).symm
  let i := actionIso (a := x) (d := probe k kv k' ≫ d) h q ha ho
  let j := (q.action (k := CommRingCat.of kv) x).whiskerIso (testsIso k kv k')
  exact (i.whisker (tests k kv k')).trans j

/-- Restrict an equivariant comparison over the power series coefficient
ring to tensor product tests and identify the constant side by base change. -/
def compareExtended (ho : Set.range (sectionOrbit b ε).left ⊆ U)
    (i : Picard.ActionIso
      (q.action (k := CommRingCat.of (kv ⊗[k] k')) (probe k kv k' ≫ baseParameter (k := k) x k'))
      (q.action (k := CommRingCat.of (kv ⊗[k] k')) (probe k kv k' ≫ d))) :
    Picard.ActionIso (extendedAction q d)
      ((q.action (k := CommRingCat.of kv) x).whisker (oldTests k kv k')) :=
  (i.symm.whisker (tests k kv k')).trans (baseIso q x (baseParameter (k := k) x k') ho rfl)

end Langlands.GroupScheme.Loop.DiscScalars
