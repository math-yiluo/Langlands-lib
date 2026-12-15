import Langlands.Global.GeneralLinearResidualIntervalJoinSlots

/-! # A singleton residue as a plane integral on joined intervals -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual

variable {n r : ℕ} {m d : Fin (n + 1) → ℕ} (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (slots : Fin r ≃ (Σ i, Fin (m i)))

/-- The chart obtained by adjoining interval `t` to the front of `t.succAbove h`.
The rank is taken from the latter interval. -/
def joinedHeightIntervalChart (t : Fin (n + 1)) (h : Fin n) : HeightIntervalChart r where
  k := n
  hk := Nat.zero_lt_of_lt h.isLt
  m := intervalJoinLengths m t h
  d := d ∘ t.succAbove
  hm := intervalJoinLengths_pos hm t h
  hd := fun i => hd (t.succAbove i)
  slots := slots.trans (intervalJoinSlotEquiv m t h)

theorem singletonCrossingProjection_unitLine (x : IntervalCentreSpace m d)
    {t j : Fin (n + 1)} (htj : t ≠ j) (hrank : d t = d j)
    {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    (hc : 0 < intervalCentreDifference hm t j u)
    (v : (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ) :
    singletonCrossingProjection hm htj hrank hc ((unitLineCoordinates u hu).symm v.val).1 = v := by
  apply Subtype.ext
  have hs := unitLineCoordinates_symm_snd_eq_singletonPole_im hm x htj hrank hu hc v
  dsimp only at hs
  rw [coe_singletonCrossingProjection_eq_pole hm x htj hrank hc, ← hs]
  have he := (unitLineCoordinates u hu).apply_symm_apply v.val
  rw [unitLineCoordinates_apply] at he
  exact he

theorem poleEntry_eq_joinedPlaneEntry (x : IntervalCentreSpace m d)
    {t : Fin (n + 1)} (ht : m t = 1) (h : Fin n) (hrank : d t = d (t.succAbove h))
    {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    (hc : 0 < intervalCentreDifference hm t (t.succAbove h) u)
    (τ : Equiv.Perm (Fin r)) (K : IntervalCentreEuclideanSpace m d → ℂ) :
    let C : HeightIntervalChart r := ⟨n + 1, Nat.succ_pos _, m, d, hm, hd, slots⟩
    let D := joinedHeightIntervalChart hm hd slots t h
    let x₀ := singletonCrossingBase hm x t (t.succAbove h) u
    let x' := intervalCentreJoinBase hm t h hrank x₀ (singletonCrossingBase_difference hm x ht hc)
    let e := intervalCentreJoinIsometry hm t h hrank
    C.poleEntry x hrank hu (intervalCentreDifference hm t (t.succAbove h) u) τ K =
      D.planeEntry x' τ (fun v => K (e v).val) := by
  intro C D x₀ x' e
  have he : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  funext y z
  unfold HeightIntervalChart.poleEntry HeightIntervalChart.planeEntry
  rw [← e.measurePreserving.integral_comp he]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  dsimp only
  congr 2
  funext i
  let w := ((unitLineCoordinates u hu).symm (e v).val).1
  have ha := intervalCentreLine_singletonPole_join hm x ht h hrank hc w
  dsimp only at ha
  have hw : singletonCrossingProjection hm (t.ne_succAbove h) hrank hc w = e v :=
    singletonCrossingProjection_unitLine hm x (t.ne_succAbove h) hrank hu hc (e v)
  rw [hw, show (intervalCentreJoinIsometry hm t h hrank).symm (e v) = v from
    e.symm_apply_apply v] at ha
  exact intervalJoinSlotEquiv_array m t h _ _ ha.1 ha.2 (slots i)

end Langlands.Global.GeneralLinearResidual
