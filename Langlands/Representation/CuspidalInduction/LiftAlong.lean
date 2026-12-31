import Langlands.Representation.CuspidalInduction.LiftDepthGeometry
import Langlands.Representation.CuspidalInduction.Geometry

/-! The strengthened segment product lifts at every level.
The common middle point guarantees that taking the quotient of
two lifted elements cannot introduce an unwanted central scalar. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}
variable [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
    {r : ℝ≥0} (j : SectionAt q (fun x => D.K x r))

theorem transfer {s : ℝ≥0} {x y : T} {a : E} (ha : a ∈ level D j x s)
    (hy : q a ∈ D.K y s) : a ∈ level D j y s :=
  (level_mem D j y s a).mpr ⟨hy,((level_mem D j _ _ _).mp ha).2⟩

theorem along_level (onto : Function.Surjective q) {s : ℝ≥0} {x y z : T}
    (dec : Along (D.K x s ⊓ D.K y s) (D.K y s) (D.K z s ⊓ D.K y s)) :
    Along (level D j x s) (level D j y s) (level D j z s) := by
  constructor
  intro e he
  obtain ⟨u,hu,v,hv,eq⟩ := dec.product (q e) ((level_mem D j _ _ _).mp he).1
  obtain ⟨a,ha,ea⟩ := (show u ∈ (level D j y s).map q by
    rw [projects D j y s onto];exact hu.2)
  have hz := transfer D j (y := z) ha (by rw [ea];exact hu.1)
  have hx : a⁻¹*e ∈ level D j x s := by
    apply transfer D j ((level D j y s).mul_mem ((level D j y s).inv_mem ha) he)
    rw [map_mul,map_inv,ea,← eq,inv_mul_cancel_left]
    exact hv.1
  exact ⟨a,hz,1,Subgroup.one_mem _,_,hx,by rw [mul_one,mul_inv_cancel_left]⟩

end CuspidalInduction.Cover

namespace CuspidalInduction
open scoped NNReal
variable {G T : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace T] [MulAction G T]

def Geometry.toDepth (D : Geometry G T) : DepthGeometry G T where
  K := D.K
  J := D.J
  compact := D.compact
  isOpen := D.isOpen
  fixes := D.fixes
  conj := D.conj
  weak := D.weak
  strict := D.strict
  left := D.left
  basis := D.basis
  nearby := D.nearby
  across := D.across
  alcove := D.alcove
  closed := D.closed
  meets := D.meets
  finite s := DepthGeometry.finite_of_cells D.alcove D.closed _ (D.grid s []).A.cell
    (D.grid s []).A.finite (D.grid s []).A.inside (D.grid s []).constant

end CuspidalInduction
