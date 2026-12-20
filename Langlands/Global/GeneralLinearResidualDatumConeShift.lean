import Langlands.Global.GeneralLinearResidualDatumConeContinuation
import Langlands.Global.GeneralLinearResidualDatumOuterShift

/-! # Shifting inversion residues along a segment -/
noncomputable section
open Langlands.GeneralLinear Langlands.Analysis Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α : Type*} {L : Fin b → α} {w : Equiv.Perm (Fin b)} {j h : Fin b}
local notation "Z" => (Fin b → ℂ)

/-- Inside the inversion cone, keep all the other possible pole factors of
the same term strictly on the small-gap side. -/
def InInversionResidueRegion (L : Fin b → α) (w : Equiv.Perm (Fin b)) (j h : Fin b)
    (x : Fin b → ℝ) : Prop :=
  InInversionCone w x ∧ ∀ p ∈ (dominantInversions L w).erase (j,h), x p.1 - x p.2 < 1

theorem InInversionResidueRegion.segment_bounds {x y : Fin b → ℝ}
    (hx : InInversionResidueRegion L w j h x) (hy : InInversionResidueRegion L w j h y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Fin b → ℂ, (fun a => (s a).re) ∈ segment ℝ x y →
      InInversionCone w (fun a => (s a).re) ∧ (∀ a, |(s a).re| ≤ ‖x‖ + ‖y‖) ∧
        δ ≤ ‖coordinateDifferenceProduct ((dominantInversions L w).erase (j,h)) 1 s‖ := by
  let J := (dominantInversions L w).erase (j,h)
  let D := fun p : Fin b × Fin b => min (1 - (x p.1 - x p.2)) (1 - (y p.1 - y p.2))
  refine ⟨∏ p ∈ J, D p, Finset.prod_pos ?_, ?_⟩
  · rintro ⟨i,k⟩ hp
    exact lt_min (sub_pos.mpr (hx.2 _ hp)) (sub_pos.mpr (hy.2 _ hp))
  rintro s ⟨u, v, hu, hv, he, h⟩
  have hr (a) : (s a).re = u * x a + v * y a := congrFun h.symm a
  refine ⟨fun p hp => ?_, fun a => ?_, ?_⟩
  · dsimp only
    rw [hr, hr]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 p hp) hu)
      (mul_le_mul_of_nonneg_left (hy.1 p hp) hv)
  · rw [hr]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hu]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm x a)
    · rw [abs_mul, abs_of_nonneg hv]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm y a)
  rw [coordinateDifferenceProduct, Complex.norm_prod]
  apply Finset.prod_le_prod₀
  · rintro ⟨i,k⟩ hp
    exact (lt_min (sub_pos.mpr (hx.2 _ hp)) (sub_pos.mpr (hy.2 _ hp))).le
  intro p _
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr]
  apply le_abs.mpr
  right
  have h₁ : D p ≤ 1 - (x p.1 - x p.2) := min_le_left _ _
  have h₂ : D p ≤ 1 - (y p.1 - y p.2) := min_le_right _ _
  linarith [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left h₂ hv,
    congrArg (· * D p) he]
/-- A scalar coefficient with a polynomial bound over the given real bases
and a holomorphic extension to an open neighbourhood of those planes. -/
def RegularOverBases (V : Set (Fin b → ℝ)) (g : Z → ℂ) : Prop :=
  (∃ U : Set Z, IsOpen U ∧ DifferentiableOn ℂ g U ∧
    ∀ s : Z, (fun k => (s k).re) ∈ V → s ∈ U) ∧
  ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s : Z, (fun k => (s k).re) ∈ V →
    ‖g s‖ ≤ A * (1 + ‖s‖) ^ N

theorem RegularOnInversionCone.residue {R : Z → ℂ} (H : RegularOnInversionCone w R)
    {x y : Fin b → ℝ} (hx : InInversionResidueRegion L w j h x)
    (hy : InInversionResidueRegion L w j h y) :
    RegularOverBases (segment ℝ x y) (inversionResidue L w R j h) := by
  obtain ⟨δ, hδ, hw⟩ := hx.segment_bounds hy
  let Q := coordinateDifferenceProduct ((dominantInversions L w).erase (j,h)) 1
  have hd : Differentiable ℂ Q := by
    unfold Q coordinateDifferenceProduct
    fun_prop
  constructor
  · refine ⟨{s | AnalyticAt ℂ R s} ∩ {s | Q s ≠ 0}, (isOpen_analyticAt ℂ R).inter
      (isOpen_ne_fun hd.continuous continuous_const), ?_, fun s hs => ?_⟩
    · intro s hs
      have hr : AnalyticAt ℂ R s := hs.1
      change DifferentiableWithinAt ℂ (R / Q) _ s
      rw [div_eq_mul_inv]
      have hn : Q s ≠ 0 := hs.2
      exact (hr.differentiableAt.mul ((hd s).inv hn)).differentiableWithinAt
    · exact ⟨H.1 s (hw s hs).1, norm_pos_iff.mp (hδ.trans_le (hw s hs).2.2)⟩
  · obtain ⟨A, N, ha, hg⟩ := H.2 (‖x‖ + ‖y‖)
    refine ⟨A / δ, N, by positivity, fun s hs => ?_⟩
    obtain ⟨hc, hreal, hq⟩ := hw s hs
    change ‖R s / Q s‖ ≤ _
    rw [norm_div, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (hg s hc hreal) hδ hq

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd} {hc : C.HasCorootChart}
    {B : HeightIntervalChart b} {x y : B.Centre} {g R : Fin C.l → (Fin b → ℂ) → ℂ}

theorem HasRegularPlaneSegment.of_each (H : ∀ i, RegularOverBases
    (segment ℝ (B.realSlots x) (B.realSlots y)) (g i)) : C.HasRegularPlaneSegment g x y := by
  choose U ho hd hm using fun i => (H i).1
  let V := {s : Z | (fun k => (s k).re) ∈ segment ℝ (B.realSlots x) (B.realSlots y)}
  obtain ⟨A, N, hA, hn⟩ := exists_common_polynomial_bound (R := g) (U := fun _ => V)
    (fun i => (H i).2)
  exact ⟨⋂ i, U i, A, N, isOpen_iInter_of_finite ho, hA,
    fun i => (hd i).mono (iInter_subset U i),
    fun s hs => ⟨mem_iInter.mpr (fun i => hm i s hs), fun i => hn i s hs⟩⟩

/-- Terms without the indicated inversion vanish on the residue plane. -/
def coneResidues (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (L : Fin b → α) (R : Fin C.l → Z → ℂ) (j h : Fin b) (i : Fin C.l) : Z → ℂ :=
  if C.weylSlot hc i h < C.weylSlot hc i j then inversionResidue L (C.weylSlot hc i) (R i) j h else 0

theorem HasConeBounds.residue_segment (H : C.HasConeBounds hc R)
    (hxy : ∀ i, C.weylSlot hc i h < C.weylSlot hc i j →
      InInversionResidueRegion L (C.weylSlot hc i) j h (B.realSlots x) ∧
      InInversionResidueRegion L (C.weylSlot hc i) j h (B.realSlots y)) :
    C.HasRegularPlaneSegment (C.coneResidues hc L R j h) x y := by
  apply HasRegularPlaneSegment.of_each
  intro i
  unfold coneResidues
  split
  · rename_i hi
    exact (H i).residue (hxy i hi).1 (hxy i hi).2
  · exact ⟨⟨univ, isOpen_univ, differentiableOn_const _, fun _ _ => mem_univ _⟩,
      0, 0, le_rfl, fun _ _ => by simp⟩

/-- On a dominant wall the grouped integral of the completed numerators
agrees with the grouped integral of the inversion residues. -/
theorem dominantEntry_eq_coneResidues {z : Fin b → ℝ} (hz : IsDominantWall L j h z)
    (hy : ∀ v i, (B.planeParameter y v i).re = z i)
    (hgap : ∀ v, B.planeParameter y v j - B.planeParameter y v h = 1)
    (f : (Fin b → ℝ) → ℂ) (R : Fin C.l → Z → ℂ) (hc : C.HasCorootChart) :
    C.dominantEntry hc L (fun i => completeInversionNumerator L (C.weylSlot hc i) (R i)) f j h B y =
      B.groupedEntry y (C.blockSum hc f (C.coneResidues hc L R j h)) := by
  unfold dominantEntry HeightIntervalChart.groupedEntry
  apply congrArg groupedPlanePairing
  funext p q v
  unfold blockSum
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [hz.residue_completeInversionNumerator _ (hy v) (hgap v), coneResidues]
  split <;> rfl

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
