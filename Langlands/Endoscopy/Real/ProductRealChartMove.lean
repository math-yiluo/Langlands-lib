import Langlands.Endoscopy.Real.ProductRealRotation
import Langlands.Endoscopy.Real.ProductRealPairMove

/-! # Signed permutations as orthogonal conjugators of rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (Space full det pairing)
open private Langlands.Endoscopy.Real.pairing_torusPairs from Langlands.Endoscopy.Real.RealTorusStatement

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
    (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    {t u : Coordinates s}

/-- Identify the quadratic space of the complex chart with the split model. -/
def chartSplit (E : ComplexChart e) : Space m ℂ ≃ₗ[ℂ] Space m ℂ :=
  E.coord.trans (torusPairs m).symm

theorem chartSplit_pairing (x y : Space m ℂ) :
    pairing m (1 : ℂˣ) (chartSplit E x) (chartSplit E y) = pairing m (complexUnit d) x y := by
  rw [Langlands.Endoscopy.Real.pairing_torusPairs, ← E.isometry]
  simp only [chartSplit,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

/-- A signed permutation in the chart, acting from source planes to target planes. -/
def chartMove (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (p : Move s) :
    full m (complexUnit d) :=
  ⟨(chartSplit E).trans ((pairMove hn p).val.trans (chartSplit E).symm), by
    intro x y
    change pairing m (complexUnit d) ((chartSplit E).symm ((pairMove hn p).val (chartSplit E x)))
      ((chartSplit E).symm ((pairMove hn p).val (chartSplit E y))) = pairing m (complexUnit d) x y
    rw [← chartSplit_pairing E, ← chartSplit_pairing E x y,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact (pairMove hn p).property _ _⟩

theorem det_chartMove (p : Move s) : (det m (complexUnit d) (chartMove hn E p)).val = flips p := by
  have he : (chartMove hn E p).val = (chartSplit E)⁻¹ * (pairMove hn p).val * chartSplit E := rfl
  change (LinearEquiv.det (chartMove hn E p).val).val = _
  rw [he,map_mul,map_mul,map_inv,mul_right_comm,inv_mul_cancel,one_mul]
  exact det_pairMove hn p

private def chartPairs : Space m ℂ ≃ₗ[ℂ] (Index s → ℂ × ℂ) :=
  (chartSplit E).trans (pairCoordinates hn)

private theorem chartPairs_move (p : Move s) (v : Space m ℂ) (i : Index s) :
    chartPairs hn E ((chartMove hn E p).val v) (p.1 i) =
      if p.2 i then (chartPairs hn E v i).swap else chartPairs hn E v i := by
  change pairCoordinates hn (chartSplit E ((chartSplit E).symm
    ((pairMove hn p).val (chartSplit E v)))) _ = _
  rw [LinearEquiv.apply_symm_apply,pairMove_apply]
  rfl

private theorem chartPairs_rotate (v : Space m ℂ) (i : Index s) :
    chartPairs hn E ((chartRotation hn E t).val v) i = pairScale (t i) (chartPairs hn E v i) := by
  obtain ⟨j,rfl⟩ := (chamberOrder hn).surjective i
  simp only [chartPairs,LinearEquiv.trans_apply,pairCoordinates_apply,chartSplit,
    LinearEquiv.apply_symm_apply,chartRotation,E.rotate_apply]
  rfl

set_option maxHeartbeats 600000 in
theorem chartMove_intertwines (p : Move s) (hp : t = act p u) :
    chartMove hn E p * chartRotation hn E t = chartRotation hn E u * chartMove hn E p := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  refine (chartPairs hn E).injective ?_
  funext j
  obtain ⟨i,rfl⟩ := p.1.surjective j
  change chartPairs hn E ((chartMove hn E p).val ((chartRotation hn E t).val v)) (p.1 i) =
    chartPairs hn E ((chartRotation hn E u).val ((chartMove hn E p).val v)) (p.1 i)
  rw [chartPairs_move,chartPairs_rotate,chartPairs_rotate,chartPairs_move,hp]
  simp only [act]
  cases p.2 i <;> simp [pairScale]

/-- When the source eigenvalue is self-inverse, its sign may be changed freely. -/
theorem act_toggle_of_inv {p : Move s} (hp : t = act p u) (i : Index s) (hi : t i = (t i)⁻¹) :
    t = act (toggle i p) u := by
  subst t
  funext j
  by_cases hj : j = i
  · subst j
    cases hb : p.2 i <;> simp [act,toggle,hb] at hi ⊢ <;> exact hi
  · simp [act,toggle,hj]

/-- In a fixed chart, regular rotations are conjugate under the complex special
orthogonal group precisely for signed coordinate changes with even flip parity. -/
theorem soConjugate_chartRotation_iff (ht : denominator t ≠ 0) :
    SOConjugate (chartRotation hn E t) (chartRotation hn E u) ↔
      ∃ p : Move s, flips p = 1 ∧ t = act p u := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨p,hp⟩ := move_of_rotation hn E ht hg
    by_cases ha : ∀ i, t i ≠ (t i)⁻¹
    · have hc : (chartMove hn E p)⁻¹ * g.val * chartRotation hn E t =
          chartRotation hn E t * ((chartMove hn E p)⁻¹ * g.val) := by
        rw [mul_assoc,hg,inv_mul_eq_iff_eq_mul,← mul_assoc,
          chartMove_intertwines hn E p hp,mul_assoc,mul_inv_cancel_left]
      have hd := rotation_centralizer_det hn E ht ha hc
      have h1 : det m (complexUnit d) g.val = 1 := g.property
      rw [map_mul,map_inv,h1,mul_one,inv_eq_one] at hd
      exact ⟨p,by rw [← det_chartMove hn E p,hd,Units.val_one],hp⟩
    · push Not at ha
      obtain ⟨i,hi⟩ := ha
      rcases flips_sign p with h|h
      · exact ⟨p,h,hp⟩
      · exact ⟨toggle i p,by rw [flips_toggle,h,neg_neg],act_toggle_of_inv hp i hi⟩
  · rintro ⟨p,he,hp⟩
    have hd : det m (complexUnit d) (chartMove hn E p) = 1 :=
      Units.ext ((det_chartMove hn E p).trans he)
    exact ⟨⟨chartMove hn E p,hd⟩,chartMove_intertwines hn E p hp⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
