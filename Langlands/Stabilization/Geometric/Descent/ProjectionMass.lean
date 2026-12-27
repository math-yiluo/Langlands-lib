import Langlands.Stabilization.Geometric.Descent.RawProjection

/-! # Independence of individual summands in the central projection -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S}

namespace InvariantExpansion

variable (Y : InvariantExpansion A e K) (hc : RationalComponentRatioStatement.{u})
    (j : Y.I) (y : InvariantRow A)
    (h : SameRationalClass q S K (Y.row j).key y.key)
    (hm : y.rep.pair.Meets S (K y.rep.i))

/-- Replace just the indicated representative, allowing its measure to change. -/
def replaceRow : InvariantExpansion A e K :=
  Y.changeRows hc (fun k => if k = j then y else Y.row k)
    (fun k => by
      by_cases hk : k = j
      · subst k
        rw [ite_eq_left rfl]
        exact h
      · rw [ite_eq_right hk]
        exact SameRationalClass.refl _)
    (fun k => by
      by_cases hk : k = j
      · rw [ite_eq_left hk]
        exact hm
      · rw [ite_eq_right hk]
        exact Y.meets k)

include hc h hm in
theorem mass_eq_of_projection (hp : f.Projection C e K)
    (hY : ∀ k, f.Realized (Y.row k)) (hy : f.Realized y) :
    (Y.row j).mass K = y.mass K := by
  let W := Y.replaceRow hc j y h hm
  have hw : ∀ k, f.Realized (W.row k) := by
    intro k
    change f.Realized (if k = j then y else Y.row k)
    split
    · exact hy
    · exact hY k
  have he : (∑ k : Y.I, (Y.row k).mass K) =
      ∑ k : Y.I, (if k = j then y else Y.row k).mass K :=
    (hp.projects Y hY).symm.trans (hp.projects W hw)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun k => (if k = j then y else Y.row k).mass K)
      (Finset.mem_univ j), ite_eq_left rfl] at he
  apply add_right_cancel (b := ∑ k ∈ Finset.univ.erase j, (Y.row k).mass K)
  refine he.trans (congrArg (y.mass K + ·) (Finset.sum_congr rfl ?_))
  intro k hk
  rw [ite_eq_right (Finset.mem_erase.mp hk).1]

end InvariantExpansion

/-- Raw projection fixes the total mass, including both normalization factors,
of each contributing simultaneous rational class. -/
theorem RawInvariant.Projection.mass_eq (hp : f.Projection C e K)
    (hc : RationalComponentRatioStatement.{u}) {y z : InvariantRow A}
    (hy : f.Realized y) (hz : f.Realized z) (he : y.label = e)
    (hm : y.rep.pair.Meets S (K y.rep.i)) (hn : z.rep.pair.Meets S (K z.rep.i))
    (h : SameRationalClass q S K y.key z.key) : y.mass K = z.mass K := by
  obtain ⟨Y, hY⟩ := hp.finite
  obtain ⟨j, hj⟩ := Y.covers y.rep he hm
  exact (Y.mass_eq_of_projection hc j y hj hm hp hY hy).symm.trans
    (Y.mass_eq_of_projection hc j z (hj.trans h hc) hn hp hY hz)

end Langlands.Stabilization.Geometric.Descent
