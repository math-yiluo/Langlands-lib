import Langlands.Endoscopy.Weighted.CentralProjection.StableProjection
import Langlands.Endoscopy.Weighted.CentralProjection.ModelComparisonProof
import Langlands.Endoscopy.Weighted.CentralProjection.ProjectedUnitProof
import Langlands.Endoscopy.Weighted.CentralProjection.ParameterTowerProof
import Langlands.Endoscopy.Weighted.CentralProjection.FixedDualProof
import Langlands.Endoscopy.Weighted.StableTowerTransportProof

/-! # Transport of the stable value along central projection -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open Nonstandard Module ValuativeRel

universe i v u t

variable {E : Type u} [Field E] [ValuativeRel E] {K : ModelField E}
  {D : BasedDatum.{i,v,v}} {x : D.X →+ E} (W : ProjectionFamily.{i,v,u,t} K D x)

private theorem stable_of_nodes (hn : W.NodeComparison) : W.StableComparison := by
  obtain ⟨hf, he⟩ := fixedDual D W.ρ W.based
  have h := ((parameterTower.{i,v,v}).2 W.A W.B (restrictDual D) hf he W.M).2
  refine ⟨((parameterTower.{i,v,v}).1 W.A W.M).1,
    ((parameterTower.{i,v,v}).1 W.B W.M).1, ?_⟩
  intro hA hB
  have eq := h hA hB
  let rel := fun R S : Node W.M => R = S ∧ W.Active R
  have hm : (W.A.tower hA).Matches (W.B.tower hB) rel (fun _ _ => 1) := by
    rintro R _ ⟨rfl, hr⟩
    obtain ⟨e, he⟩ := eq R R rfl
    refine ⟨e, fun s => ⟨⟨(he s).1, Reached.next hr s⟩, (he s).2⟩⟩
  have compare (J L : Node W.M → ℂ) (hj : ∀ R h, J R = (W.node R h).original)
      (hl : ∀ R h, L R = (W.node R h).cover) (R : Node W.M) (hr : W.Active R) :
      (W.A.tower hA).stable J R = (W.B.tower hB).stable L R := by
    have hlocal : ∀ a b, rel a b → J a = 1 * L b := by
      rintro a _ ⟨rfl, ha⟩
      rw [one_mul, hj a ha, hl a ha]
      exact (hn a ha).2.2.2.2.2.2.2
    simpa only [one_mul] using StableTower.transport _ _ rel (fun _ _ => 1) J L hm
      hlocal R R ⟨rfl, hr⟩
  refine ⟨eq, compare W.originalValue W.coverValue ?_ ?_ _ .ambient, compare⟩
  · intro R hr
    exact dite_eq_left hr
  · intro R hr
    exact dite_eq_left hr

/-- The form for simultaneous application after transporting the test criterion. -/
theorem stableProjection_of_unit {p : ℕ}
    [CharP (IsLocalRing.ResidueField (valuation E).integer) p] (hp : p.Prime)
    (hr : finrank ℤ D.X + 1 < p) (hu : RetainsUnit.{i} x) :
    W.NodeComparison ∧ W.StableComparison := by
  have hD : finrank ℤ D.Y + 1 < p := by rwa [datum_rank]
  have hi := ((descentValuation.{i,u,v,0} (E := E) p hp).1 D hD).1.1
  have hbase := (modelComparison W.initial hu).1
  have hn : W.NodeComparison := by
    intro R h
    obtain ⟨hs, ha, hd, ht, _, he, hc⟩ := modelComparison (W.node R h) hu
    have heq : ((W.node R h).a, (W.node R h).component) = (W.initial.a, W.initial.component) := by
      apply hi
      exact DFunLike.ext _ _ fun χ => (hs χ).symm.trans (hbase χ)
    exact ⟨hs, congrArg Prod.fst heq, congrArg Prod.snd heq, ha, hd, ht, he, hc⟩
  exact ⟨hn, stable_of_nodes W hn⟩

theorem stableProjection : StableProjectionStatement.{i,v,u,t} := by
  intro E _ _ p _ hp K D x W hr hx
  apply stableProjection_of_unit W hp hr
  apply retainsUnit_of_projections hp hr
  intro L e a d hs
  have hL : finrank ℤ L.Y + 1 < p := by rwa [datum_rank, e.toIntLinearEquiv.finrank_eq]
  exact (((descentValuation.{i,u,v,0} (E := E) p hp).1 L hL).2 _ _ _ hs).mp fun χ => hx (e χ)

end Langlands.Endoscopy.Weighted.CentralProjection
