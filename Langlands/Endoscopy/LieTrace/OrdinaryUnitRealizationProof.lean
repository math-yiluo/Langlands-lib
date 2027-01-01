import Langlands.Endoscopy.LieTrace.OrdinaryLocalAlignment
import Langlands.Endoscopy.Weighted.InvariantFrameExistence

/-! # Characteristic zero realization of the ordinary unit rows -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open GroupScheme Weighted Nonstandard LocalDuality OrdinaryContext
open Langlands.Ngo.PointedDatum

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

private theorem ranks (A : BasedDatum.{0,0,0}) : Module.finrank ℤ A.X = Module.finrank ℤ A.Y := by
  classical
  exact (A.datum.toLinearMap.toPerfPair.trans
    (Module.Free.chooseBasis ℤ A.Y).toDualEquiv.symm).finrank_eq

/-- Realize both prescribed models using the joint action on the two pinnings. -/
theorem ordinaryUnitRealization : OrdinaryUnitRealizationStatement := by
  intro n
  refine ⟨ordinaryRegularBound n, ?_⟩
  intro F K _ _ _ _ _ _ _ _ G H _ _ _ _ C D hpin h ht hu hr hb M N hM hN hn ψ P Q hP hQ hm f u hf hU
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let φ := IsAlgClosure.equiv F (SeparableClosure F) K
  have hp := hasPinnedDualGroups_iff_pinnedDuality.mpr hpin
  obtain ⟨Γ, _, _, _, hdisc, ρG, d, π, hd⟩ := hp.exists_unramified φ M N hM hN
  let A := pinningDatum C.pinS
  have hA : Module.finrank ℤ A.X ≤ n := (ranks A).trans_le hr
  let e := frameEquiv (ambientAction ρG)
  let es : Unit → FrameSpace (ambientAction ρG) ≃ₗ[ℝ] RealCocharacters d.H := fun _ => e
  obtain ⟨R⟩ := RowModels.nonempty hd hp hM hN e es
  exact ⟨A, Γ, _, _, _, hdisc, ρG, d, π, _, _, _, _, e, es, R.data, hA, HEq.rfl, HEq.rfl,
    R.good, R.rows hA hb h ht hu hn P Q hP hQ hm f u hf hU⟩

end Langlands.Endoscopy.LieTrace
