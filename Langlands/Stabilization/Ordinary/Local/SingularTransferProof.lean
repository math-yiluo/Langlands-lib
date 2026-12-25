import Langlands.Stabilization.Ordinary.Local.SingularTransfer
import Langlands.Stabilization.Ordinary.Local.ShalikaCoordinatesProof
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Characterization of singular transfer by the regular rows -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

/-- A finite set of interpolating tests detects all columns of the transpose. -/
theorem singularTransfer : SingularTransferStatement.{u,v,w,z} := by
  classical
  intro A B m T hT F H hnear hdet J K _ _ b d g h hg hh
  obtain ⟨s, hs⟩ := (shalikaCoordinates A F J b).1
  let x (j : J) := A.classOf (s fun i => if i = j then 1 else 0)
  have hx (i j : J) : (b i).val (x j) = if i = j then 1 else 0 := hs _ _
  let C (k : K) (j : J) := (d k).val (T (x j))
  have hsource : ∀ᶠ i in F, ∀ j, A.eval i (x j) = shalikaCoord b hg i j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [shalika_expansion b hg (x j)] with i hi
    simpa [hx] using hi
  have hreg : ∀ᶠ y in H, ∀ hy : y ∈ m.regular, ∀ j,
      B.eval y (T (x j)) = ∑ i ∈ (m.coeff ⟨y, hy⟩).support,
        m.coeff ⟨y, hy⟩ i * shalikaCoord b hg i j := by
    filter_upwards [hnear _ hsource] with y hy
    intro hr j
    have e := LinearMap.congr_fun (dualMap_eval hT ⟨y, hr⟩) (x j)
    simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] at e
    refine e.trans (Finset.sum_congr rfl fun i hi => ?_)
    rw [show A.eval i (x j) = _ from hy hr hi j]
  have rows (Δ : K → J → ℂ) : MatchesGermRows m b d hg hh Δ ↔ C = Δ := by
    constructor
    · intro hΔ
      funext k j
      apply ((shalikaCoordinates B H K d).2 _ hdet h hh (fun l => Δ l j) (T (x j))).mp _ k
      filter_upwards [hreg, hΔ] with y hy hrow
      exact fun hr => (hy hr j).trans (hrow hr j)
    · rintro rfl
      have hstable : ∀ᶠ y in H, ∀ j,
          B.eval y (T (x j)) = ∑ k, shalikaCoord d hh y k * C k j :=
        eventually_all.mpr fun j => shalika_expansion d hh _
      filter_upwards [hreg, hstable] with y hy hy'
      exact fun hr j => (hy hr j).symm.trans (hy' j)
  have recover (Δ : K → J → ℂ) (hΔ : ∀ k, T.dualMap (d k).val = ∑ j, Δ k j • (b j).val) :
      C = Δ := by
    funext k j
    simpa [C, LinearMap.sum_apply, hx] using LinearMap.congr_fun (hΔ k) (x j)
  have expand : ∃ Δ : K → J → ℂ, ∀ k, T.dualMap (d k).val = ∑ j, Δ k j • (b j).val := by
    have hmem (k : K) : T.dualMap (d k).val ∈ geometricAt A F := by
      refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
      exact (Submodule.mem_dualAnnihilator _).mp (d k).property _ (hnear.transfer_vanishing hT hdet hf)
    let t (k : K) : geometricAt A F := ⟨_, hmem k⟩
    refine ⟨fun k j => b.repr (t k) j, fun k => ?_⟩
    have he := congrArg (geometricAt A F).subtype (b.sum_repr (t k))
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he.symm
  refine ⟨⟨C, (rows _).mpr rfl, fun Δ hΔ => ((rows _).mp hΔ).symm⟩, fun Δ => ?_⟩
  rw [rows]
  refine ⟨?_, recover Δ⟩
  obtain ⟨D, hD⟩ := expand
  intro e
  rwa [← e, recover D hD]

end Langlands.Stabilization.Ordinary.Local
