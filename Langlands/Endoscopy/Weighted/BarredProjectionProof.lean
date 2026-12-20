import Langlands.Endoscopy.Weighted.BarredProjection
import Langlands.Endoscopy.Weighted.RealDualTorusProof
import Langlands.Endoscopy.Weighted.LeviCenterProductProof

/-! # Surjections of fixed centres in the barred projection -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard

private theorem ontoCenterQuotient_of_sup {T U : Type*} [CommGroup T] [CommGroup U]
    {f : T →* U} {P N : Subgroup T} {Q K : Subgroup U}
    (hN : N ≤ P) (hf : N ≤ K.comap f) (hQ : Q = P.map f ⊔ K) :
    OntoCenterQuotient f P N Q K := by
  rw [hQ]
  refine ⟨hN, le_sup_right, Subgroup.map_le_iff_le_comap.mp le_sup_left, hf, ?_⟩
  intro y hy
  obtain ⟨_, ⟨x, hx, rfl⟩, k, hk, rfl⟩ := Subgroup.mem_sup.mp hy
  exact ⟨x, hx, by rwa [inv_mul_cancel_left]⟩

private theorem neutral_le {D : BasedDatum.{0,0,0}} (S : Subgroup (DualTorus D)) :
    dualNeutral D S ≤ S := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- The three arrows of (15) are onto, and the projected translations together
with the full fixed centre of the larger Levi generate the target. -/
theorem barredProjection (D K B : BasedDatum.{0,0,0}) :
    BarredProjectionStatement D K B := by
  intro P hspan
  obtain ⟨hR, hL, _, _⟩ := leviCenterProduct K _ _ P.levi
  obtain ⟨hRad, hLad, hle, hprod⟩ := leviCenterProduct B _ _ P.leviAd
  obtain ⟨_, hmapDK, _, hD⟩ := realDualTorus D K
  obtain ⟨hsup, hmapKB, _, hK⟩ := realDualTorus K B
  have hB := (realDualTorus B B).2.2.2
  have hfirst : dualNeutral K P.R = (dualNeutral D P.F).map P.τ ⊔ dualNeutral K P.L := by
    unfold BarredProjection.Spans at hspan
    rw [(hK _ hR).1, hspan, hsup, (hD _ P.kernel).1,
      (hK _ hL).1, BarredProjection.τ, hmapDK]
  have hr : (dualNeutral K P.R).map P.adjoint = dualNeutral B P.Rad := by
    rw [(hK _ hR).1, (hB _ hRad).1, BarredProjection.adjoint, hmapKB, P.restrictR]
  have hl : (dualNeutral K P.L).map P.adjoint = dualNeutral B P.Lad := by
    rw [(hK _ hL).1, (hB _ hLad).1, BarredProjection.adjoint, hmapKB, P.restrictL]
  have hsub : dualNeutral K P.L ≤ dualNeutral K P.R := hfirst.symm ▸ le_sup_right
  have hsubAd : dualNeutral B P.Lad ≤ dualNeutral B P.Rad := by
    rw [← hl, ← hr]
    exact Subgroup.map_mono hsub
  have hsurj : P.Surjections := by
    refine ⟨ontoCenterQuotient_of_sup bot_le bot_le hfirst,
      ontoCenterQuotient_of_sup hsub (Subgroup.map_le_iff_le_comap.mp hl.le) ?_,
      ontoCenterQuotient_of_sup hsubAd (neutral_le P.Lad) ?_⟩
    · rw [hr, sup_eq_left.mpr hsubAd]
    · rw [Subgroup.map_id, sup_comm]
      exact hprod
  have hconnected : dualNeutral B P.Rad =
      dualNeutral B P.Lad ⊔ (dualNeutral D P.F).map P.τad := by
    rw [← hr, hfirst, Subgroup.map_sup, Subgroup.map_map, hl, sup_comm]
    rfl
  have hfull : P.Rad = P.Lad ⊔ (dualNeutral D P.F).map P.τad := by
    calc
      P.Rad = P.Lad ⊔ dualNeutral B P.Rad := hprod
      _ = _ := by rw [hconnected, ← sup_assoc, sup_eq_left.mpr (neutral_le P.Lad)]
  refine ⟨hsurj, hfull, fun hF => le_antisymm ?_ ?_⟩
  · exact hfull.le.trans (sup_le_sup_left (Subgroup.map_mono (neutral_le P.F)) _)
  · exact sup_le hle (Subgroup.map_le_iff_le_comap.mpr hF)

end Langlands.Endoscopy.Weighted
