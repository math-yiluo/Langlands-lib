import Langlands.Endoscopy.Real.ProductRealGeometric

/-! # Galois cocycle of a signed plane change -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticCohomology
open EvenOrthogonal (Space Half full det special)

namespace EllipticPlanes.ComplexChart

variable {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z} {E : ComplexChart e}

/-- The sign of each coordinate of a toral cocycle survives every torus correction. -/
theorem real_iff_of_sign_cocycle {g : full m (complexUnit d)} {b : PairSigns m}
    (hg : E.HasCocycle g (ellipticSigns m b)) (a : Points m) :
    (∃ n, ExtendsReal (g * E.rotate a) n) ↔ b = 1 ∧ ∃ u, includeCircle m u = a := by
  rw [extendsReal_iff, ← sigma_fixed_iff]
  have hc := E.cocycle_mul hg a
  constructor
  · intro h
    have h1 : E.HasCocycle (g * E.rotate a) 1 := by
      intro x
      rw [map_one]
      exact h x
    have hz := E.cocycle_unique hc h1
    rw [← mul_div_assoc, div_eq_one] at hz
    replace hz := congrArg (· / sigma m a) hz
    rw [mul_div_cancel_right] at hz
    have hb : b = 1 := by
      funext i
      have hp := boundary_pos a i
      change 0 < (↑((a / sigma m a) i) : ℂ).re at hp
      rw [← hz] at hp
      change 0 < (((b i : ℤˣ) : ℤ) : ℂ).re at hp
      rcases Int.units_eq_one_or (b i) with hi | hi
      · exact hi
      · norm_num [hi] at hp
    rw [hb, map_one, eq_comm, div_eq_one] at hz
    exact ⟨hb, hz.symm⟩
  · rintro ⟨rfl,ha⟩
    rw [map_one,ha,div_self',one_mul] at hc
    intro x
    specialize hc x
    rw [map_one] at hc
    exact hc

end EllipticPlanes.ComplexChart

namespace ProductGlobalization.Cartan

open TorusCocycle
open private chartPairs chartPairs_move from Langlands.Endoscopy.Real.ProductRealChartMove

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z z' : PairSigns m} {e : Chart d z} {f : Chart d z'}
    (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (B : ComplexChart f) (p : Move s)

/-- The permutation of planes in their chart order. -/
def planeOrder (hn : s.NO = 2 * (m + 1)) (p : Move s) : Equiv.Perm (Half m) :=
  (chamberOrder hn).trans (p.1.trans (chamberOrder hn).symm)

/-- Signs of target planes indexed by the source planes. -/
def planeSigns (hn : s.NO = 2 * (m + 1)) (p : Move s) (b : PairSigns m) : PairSigns m :=
  b ∘ planeOrder hn p

private theorem chartPairs_order (x : Space m ℂ) (i : Half m) :
    chartPairs hn E x (chamberOrder hn i) = E.coord x i := by
  simp only [chartPairs,LinearEquiv.trans_apply,pairCoordinates_apply,chartSplit,
    LinearEquiv.apply_symm_apply]

theorem chartMove_apply (x : Space m ℂ) (i : Half m) :
    E.coord ((chartMove hn E p).val x) (planeOrder hn p i) =
      if p.2 (chamberOrder hn i) then (E.coord x i).swap else E.coord x i := by
  have he : chamberOrder hn (planeOrder hn p i) = p.1 (chamberOrder hn i) :=
    (chamberOrder hn).apply_symm_apply _
  rw [← chartPairs_order hn E _ (planeOrder hn p i),he,chartPairs_move,chartPairs_order]

/-- First act by the signed move in the source chart, then align its ordered
pairs with the target chart. -/
def planeChange (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (B : ComplexChart f)
    (p : Move s) : full m (complexUnit d) := E.transition B * chartMove hn E p

theorem planeChange_intertwines {t u : Coordinates s} (hp : t = act p u) :
    planeChange hn E B p * chartRotation hn E t = chartRotation hn B u * planeChange hn E B p := by
  rw [planeChange,mul_assoc,chartMove_intertwines hn E p hp,← mul_assoc,chartRotation,
    E.transition_intertwines B, mul_assoc]
  rfl

theorem planeChange_det : (det m (complexUnit d) (planeChange hn E B p)).val =
    (det m (complexUnit d) (E.transition B)).val * flips p := by
  rw [planeChange,map_mul,Units.val_mul,det_chartMove]

theorem planeChange_cocycle : E.HasCocycle (planeChange hn E B p)
    (ellipticSigns m (planeSigns hn p z' / z)) := by
  intro x
  apply B.coord.injective
  change B.coord (star ((E.transition B).val ((chartMove hn E p).val x))) =
    B.coord ((E.transition B).val ((chartMove hn E p).val
      ((E.rotate (ellipticSigns m (planeSigns hn p z' / z))).val (star x))))
  rw [B.conjugation,E.transition_apply,E.transition_apply]
  funext j
  obtain ⟨i,rfl⟩ := (planeOrder hn p).surjective j
  rw [chartMove_apply, E.rotate_apply,E.conjugation,← descent_relative]
  simp only [descent,chartMove_apply]
  cases p.2 (chamberOrder hn i) <;> rfl

theorem planeChange_real_iff (a : Points m) :
    (∃ n, ExtendsReal (planeChange hn E B p * E.rotate a) n) ↔
      planeSigns hn p z' = z ∧ ∃ u, includeCircle m u = a := by
  rw [ComplexChart.real_iff_of_sign_cocycle (planeChange_cocycle hn E B p), div_eq_one]

variable {t u : Coordinates s}

/-- The determinant test includes the relative orientation of the two charts. -/
theorem soConjugate_iff_planeChange (ht : denominator t ≠ 0) :
    SOConjugate (chartRotation hn E t) (chartRotation hn B u) ↔
      ∃ p : Move s, t = act p u ∧ planeChange hn E B p ∈ special m (complexUnit d) := by
  constructor
  · rintro ⟨g,hg⟩
    have hi : (E.transition B)⁻¹ * g.val * chartRotation hn E t =
        chartRotation hn E u * ((E.transition B)⁻¹ * g.val) := by
      rw [mul_assoc,hg,inv_mul_eq_iff_eq_mul,← mul_assoc,chartRotation,chartRotation,
        E.transition_intertwines B,mul_assoc,mul_inv_cancel_left]
    obtain ⟨q,hq⟩ := move_of_rotation hn E ht hi
    by_cases ha : ∀ i, t i ≠ (t i)⁻¹
    · have hc : (planeChange hn E B q)⁻¹ * g.val * chartRotation hn E t =
          chartRotation hn E t * ((planeChange hn E B q)⁻¹ * g.val) := by
        rw [mul_assoc,hg,inv_mul_eq_iff_eq_mul,← mul_assoc,
          planeChange_intertwines hn E B q hq,mul_assoc,mul_inv_cancel_left]
      have hd := rotation_centralizer_det hn E ht ha hc
      have h1 : det m (complexUnit d) g.val = 1 := g.property
      rw [map_mul,map_inv,h1,mul_one,inv_eq_one] at hd
      exact ⟨q,hq,hd⟩
    · push Not at ha
      obtain ⟨i,hi'⟩ := ha
      rcases EvenOrthogonal.det_eq_one_or_neg_one (planeChange hn E B q) with hd|hd
      · exact ⟨q,hq,Units.ext hd⟩
      · refine ⟨toggle i q,act_toggle_of_inv hq i hi',?_⟩
        change det m _ _ = 1
        apply Units.ext
        rw [planeChange_det,flips_toggle,mul_neg,← planeChange_det hn E B q,hd,neg_neg,Units.val_one]
  · rintro ⟨q,hq,h1⟩
    exact ⟨⟨_,h1⟩,planeChange_intertwines hn E B q hq⟩

/-- A special conjugator of regular rotations can be chosen with toral Galois
cocycle, even when a coordinate is self-inverse. -/
theorem soConjugate_with_cocycle (ht : denominator t ≠ 0)
    (h : SOConjugate (chartRotation hn E t) (chartRotation hn B u)) :
    ∃ (g : special m (complexUnit d)) (b : PairSigns m),
      g.val * chartRotation hn E t = chartRotation hn B u * g.val ∧
      E.HasCocycle g.val (ellipticSigns m b) := by
  obtain ⟨q,hq,h1⟩ := (soConjugate_iff_planeChange hn E B ht).mp h
  exact ⟨⟨_,h1⟩,_,planeChange_intertwines hn E B q hq,planeChange_cocycle hn E B q⟩

end ProductGlobalization.Cartan
end Langlands.Endoscopy.Real
