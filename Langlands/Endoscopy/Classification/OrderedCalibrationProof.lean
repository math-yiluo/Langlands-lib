import Langlands.Endoscopy.Classification.OrderedCalibration
import Langlands.Endoscopy.Classification.OrderedCoefficientsProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof

/-! # Agreement on all lifts and transport of local solutions -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital.Ordered
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer LocalGroup
open scoped PointInstances
universe b g z
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

private theorem row_adjust (n : Datum F) (a : ℂˣ) (c : n.S.CentralMeasures)
    (r : n.S.TorusMeasures) (p : n.N.rows n.E) (f : n.X.tests.Test) :
    ((n.adjust a).localMatching c r).rows.row p f =
      (a : ℂ) * (n.localMatching c r).rows.row p f := by
  have h (q : rationalPoints n.X.G) : n.N.extend n.E (n.adjust a).A.Δ p.val q =
      (a : ℂ) * n.N.extend n.E n.A.Δ p.val q := by
    unfold NormData.extend
    split
    · exact Units.val_mul _ _
    · exact (mul_zero _).symm
  change ((n.adjust a).A.rows n.X.d n.conv n.reps).row p f =
    (a : ℂ) * (n.A.rows n.X.d n.conv n.reps).row p f
  unfold Factors.rows
  erw [Factors.row_apply, Factors.row_apply, mul_left_comm (a : ℂ), Finset.mul_sum _ _ (a : ℂ)]
  refine congrArg (n.N.twistRoot * ·) (Finset.sum_congr rfl ?_)
  intro q _
  erw [h, mul_assoc]
  rfl

private theorem solutions (n : Datum F) (a : ℂˣ) (c : n.S.CentralMeasures)
    (r : n.S.TorusMeasures) (v : LocalMatching.LocalSolutions.{b,z} (n.localMatching c r)) :
    Nonempty (LocalMatching.LocalSolutions.{b,z} ((n.adjust a).localMatching c r)) := by
  let _ := v.topology
  let _ := v.zeroDim
  refine ⟨{ T := v.T, chart := ⟨v.chart.source,v.chart.target,v.chart.matching⟩, germs := ?_ }⟩
  intro f t
  obtain ⟨V,ht,hV,k,hk⟩ := v.germs f t
  refine ⟨V,ht,hV,(a : ℂ) • k,fun p hp => ?_⟩
  erw [map_smul, smul_eq_mul, row_adjust]
  exact congrArg ((a : ℂ) * ·) (hk p hp)

private theorem matches_aligned {L P N : LocalGroup.{g}} (D : Ordered F L P N) (m : Datum F)
    (R : D.m.N.Pairs D.m.E → m.N.Pairs m.E → Prop) (f : SchwartzBruhat L.X)
    (k : P.X × N.X → ℂ) : (D.aligned m R).Matches f k ↔
    D.Matches f (((m.calibration D.m R : ℂˣ) : ℂ)⁻¹ • k) := by
  let a := m.calibration D.m R
  constructor
  · rintro ⟨h,hh,he⟩
    exact ⟨(a : ℂ)⁻¹ • h,fun x => congrArg ((a : ℂ)⁻¹ * ·) (hh x),
      (D.m.adjust_iff a _ _).mp he⟩
  · rintro ⟨h,hh,he⟩
    refine ⟨(a : ℂ) • h,fun x => ?_,(D.m.adjust_iff a _ _).mpr ?_⟩
    · change (a : ℂ) * h x = k (D.pairPoint x)
      have hhx : h x = (a : ℂ)⁻¹ * k (D.pairPoint x) := hh x
      rw [hhx, mul_inv_cancel_left₀ a.ne_zero]
    · rw [inv_smul_smul₀ a.ne_zero]
      exact he

theorem orderedCalibration : OrderedCalibrationStatement.{b,g,z} := by
  intro F _ _ _ _ _ L P N D m R n d a roots cycles
  refine ⟨?_,fun h => dite_eq_right h,matches_aligned D m R,solutions n a⟩
  intro x y h
  have nonempty : ∃ x y, R x y := ⟨x,y,h⟩
  have hh : ∃ i j, R i j ∧ d.m.reduced i = 1 * m.reduced j := by
    refine ⟨nonempty.choose,nonempty.choose_spec.choose,nonempty.choose_spec.choose_spec,?_⟩
    change (n.adjust (m.calibration n R)).reduced _ = _
    erw [(Datum.orderedCoefficients.{b,g} n).2.1, Datum.calibration, dite_eq_left nonempty,
      div_mul_cancel, one_mul]
  have he := (Bifactor.leviBifactor n.A.relative m.A.relative R roots cycles).2
    d.m.reduced m.reduced 1 (Datum.orderedCoefficients.{b,g} d.m).1
    (Datum.orderedCoefficients.{b,g} m).1 hh x y h
  rw [one_mul] at he
  have ha : a * n.reduced x = m.reduced y :=
    ((Datum.orderedCoefficients.{b,g} n).2.1 a x).symm.trans he
  exact ⟨he, by rw [← ha, mul_div_cancel_right]⟩

end Langlands.Endoscopy.Classification.PacketTable.Orbital.Ordered
