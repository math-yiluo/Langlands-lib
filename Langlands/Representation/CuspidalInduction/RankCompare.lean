import Langlands.Representation.CuspidalInduction.Segments
/-! Recover the density of equal-dimensional refined cells by considering
a maximal refined rank inside a relatively open piece of an old cell.
No generic-position assumption is made about the cutting hyperplanes. -/
noncomputable section
namespace CuspidalInduction
open Filter Topology
universe u v w a
variable {T : Type v} [TopologicalSpace T]

namespace Strata
variable (A B : Strata T)

def RankBound : Prop := ∀ x, (∀ᶠ y in 𝓝 x, y ∈ A.cell x → y ∈ B.cell x) →
    A.grade x ≤ B.grade x

theorem subdivide (sub : ∀ x, B.cell x ⊆ A.cell x)
    (upper : B.RankBound A) (lower : A.RankBound B) : A.Refined B := by
  have le (x : T) : B.grade x ≤ A.grade x := upper x (Eventually.of_forall fun _ h => sub x h)
  refine ⟨sub,le,?_⟩
  intro x O op hx
  let S := O ∩ A.cell x
  obtain ⟨y,hy,e⟩ := B.high S ⟨x,hx,A.inside x⟩
  have eq := A.same hy.2
  have reverse : A.grade y ≤ B.grade y := by
    apply lower
    filter_upwards [op.mem_nhds hy.1,B.near_top S e] with z ho h
    intro hz
    exact h ⟨ho,eq ▸ hz⟩
  exact ⟨y,hy.1,hy.2,(le_antisymm (le y) reverse).trans (A.rank hy.2)⟩

end Strata

end CuspidalInduction
