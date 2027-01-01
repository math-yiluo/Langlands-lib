import Langlands.Endoscopy.SimultaneousTransfer.MatrixChamber
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
import Langlands.Group.GL.WeightChamberProof
import Langlands.Group.GL.WeightRayProof

/-! # Pulling simultaneous matrix power tests back to the Levi -/

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
open Langlands.GroupScheme Langlands.GeneralLinear BlockShape
open scoped PointInstances
open private LeviDescent.jConj from Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
universe u v r
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Matrix tests detect a geometric chamber, control diagonal entries and
transporters, and hold uniformly along the given ray on compact matrix images. -/
theorem matrixChamber : MatrixChamberStatement.{u,v,r} := by
  intro F _ _ G M _ _ α β n L B K _ I A π w b hπ hb hw hbound hlast hfirst
  obtain ⟨st, diag⟩ := (weightChamber π hπ b hb).2.2.2 B w hw hbound hlast hfirst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hgal
    refine ⟨?_, ?_, ?_⟩
    · intro σ m hm i
      obtain ⟨j, f, g, hf, hπf, hg, he⟩ := hgal σ i
      rw [he]
      have ht := ((weightRay B w π).1 f hf _).mpr (hm j)
      rw [hπf] at ht
      exact (st _ ht).1 g hg
    · intro m hm a i
      have ha : L.geometricGroupMap a ∈ L.geometricGroupMap.range := ⟨a, rfl⟩
      have he : (rationalTwist (geometricTwist α)).conj (L.geometricGroupMap a)
          (L.geometricInclusion m) =
          L.geometricInclusion ((rationalTwist (geometricTwist β)).conj a m) :=
        LeviDescent.jConj L a m
      rw [← he, A.conj]
      exact (st _ (hm i)).1 _ ((A.levi _).mp ha i)
    · intro m hm l hl x hx
      refine (A.levi x).mpr fun i => (st _ (hm i)).2.1 _ (hl i) _ ?_
      rw [← hx, A.conj, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro m hm i
    exact (st _ (hm i)).2.2
  · intro m d hd
    exact forall_congr' fun i => (diag _ _ (hd i)).1
  · rintro p ⟨x, m, hm, he⟩
    refine ⟨x, fun i => ?_⟩
    have ht := hm i
    rw [he, A.conj] at ht
    constructor
    · intro g hg
      apply (st _ ht).2.1 _ hg
      simp only [mul_assoc, mul_inv_cancel_left]
    · intro d hd
      apply ((diag d _ hd).2 _ ht (A.rep i x)⁻¹ ?_).2
      simp only [mul_assoc, mul_inv_cancel, mul_one]
  · intro hI S a hcompact hlevi ha
    have ht (i : I) := (weightRay.{v,v} B w π).2 hπ hw _ (hcompact i) (by
      rintro _ ⟨m, hm, rfl⟩
      exact hlevi i m hm)
    filter_upwards [eventually_all.mpr ht] with k hk
    intro m hm i
    rw [ha k i m hm]
    exact hk i _ ⟨m, hm, rfl⟩

end Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
