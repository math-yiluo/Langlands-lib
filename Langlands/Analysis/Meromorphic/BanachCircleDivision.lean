import Langlands.Analysis.Meromorphic.AffineLineCircleAverage
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.SeveralComplex.HolomorphicSliceDivision

/-! # Removing a holomorphic clearing factor by Banach-valued circle averages -/

noncomputable section

open Filter Metric Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Average the quotient of a Banach-valued numerator and a scalar denominator
on the circle of radius `|R|` in direction `v` through the given centre. -/
def affineLineCircleQuotient (d : P → ℂ) (N : P → B) (v : P) (R : ℝ) : P → B :=
  affineLineCircleAverage (fun z => (d z)⁻¹ • N z) v R

/-- Near a point at which the denominator has a nonzero germ, a family with
holomorphic separating scalar evaluations is recovered by the circle quotient
of its continuous numerator. -/
theorem exists_eqOn_affineLineCircleQuotient [CompleteSpace B] [LocallyCompactSpace P]
    {I : Type*} (L : I → B →L[ℂ] ℂ)
    (hsep : ∀ a b, (∀ i, L i a = L i b) → a = b)
    {V : Set P} (hV : IsOpen V) {z₀ : P} (hz₀ : z₀ ∈ V)
    {d : P → ℂ} (hd : DifferentiableOn ℂ d V) (hne : ¬ d =ᶠ[𝓝 z₀] 0)
    {q : P → B} (hhol : ∀ i, DifferentiableOn ℂ (fun z => L i (q z)) V)
    (hN : ContinuousOn (fun z => d z • q z) V) :
    ∃ (v : P) (R : ℝ) (W : Set P), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ V ∧ 0 < R ∧
      ContinuousOn (affineLineCircleQuotient d (fun z => d z • q z) v R) W ∧
      EqOn q (affineLineCircleQuotient d (fun z => d z • q z) v R) W := by
  obtain ⟨v, R, W, hW, hzW, hWV, hR, hR₂, hdisc, hnonzero⟩ :=
    exists_open_division_circle hV hz₀ hd hne
  let D := V ∩ d ⁻¹' ({0}ᶜ : Set ℂ)
  let F (z : P) := (d z)⁻¹ • (d z • q z)
  have hD (z : P) (hz : z ∈ D) : d z ≠ 0 := hz.2
  have hF : ContinuousOn F D :=
    ((hd.continuousOn.mono inter_subset_left).inv₀ hD).smul (hN.mono inter_subset_left)
  have hmaps (z : P) (hz : z ∈ W) :
      MapsTo (fun ζ : ℂ => z + ζ • v) (sphere 0 |R|) D := by
    intro ζ hζ
    rw [abs_of_pos hR] at hζ
    exact ⟨hdisc z hz (closedBall_subset_ball hR₂ (sphere_subset_closedBall hζ)),
      hnonzero z hz ζ hζ⟩
  refine ⟨v, R, W, hW, hzW, hWV, hR, continuousOn_affineLineCircleAverage hW hF hmaps, ?_⟩
  intro z hz
  refine eq_affineLineCircleAverage_of_evaluations L hsep
    (hF.comp (by fun_prop) (hmaps z hz)) ?_ ?_
  · intro i
    have hmap : MapsTo (fun ζ : ℂ => z + ζ • v) (closedBall 0 |R|) V := by
      rw [abs_of_pos hR]
      exact (hdisc z hz).mono_left (closedBall_subset_ball hR₂)
    exact ((hhol i).comp (by fun_prop) hmap).diffContOnCl_ball Subset.rfl
  · intro ζ hζ i
    have hζd := hD _ (hmaps z hz hζ)
    change L i (q (z + ζ • v)) = L i (F (z + ζ • v))
    rw [show F (z + ζ • v) = q (z + ζ • v) by
      simp only [F, smul_smul, inv_mul_cancel₀ hζd, one_smul]]

/-- A nontrivial holomorphic clearing factor on a connected open domain can
be removed on any open subset where the separating scalar tests are holomorphic. -/
theorem continuousOn_of_holomorphic_smul [CompleteSpace B] [LocallyCompactSpace P]
    {I : Type*} (L : I → B →L[ℂ] ℂ)
    (hsep : ∀ a b, (∀ i, L i a = L i b) → a = b)
    {U V : Set P} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hV : IsOpen V) (hVU : V ⊆ U) {d : P → ℂ}
    (hd : DifferentiableOn ℂ d U) (hne : ∃ z ∈ U, d z ≠ 0)
    {q : P → B} (hhol : ∀ i, DifferentiableOn ℂ (fun z => L i (q z)) V)
    (hN : ContinuousOn (fun z => d z • q z) V) :
    ContinuousOn q V := by
  intro z hz
  have hne' : ¬ d =ᶠ[𝓝 z] 0 := by
    intro he
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hV z hz
    obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff_ball.mp he
    have ht := exists_ne_zero_of_differentiableOn hU hUc hd hne
      Metric.isOpen_ball ((ball_subset_ball (min_le_left ε δ)).trans (hB.trans hVU))
      ⟨z, mem_ball_self (lt_min hε hδ)⟩
    obtain ⟨t, ht, htne⟩ := ht
    exact htne (hδe t (ball_subset_ball (min_le_right ε δ) ht))
  obtain ⟨v, R, W, hW, hzW, -, -, hc, heq⟩ :=
    exists_eqOn_affineLineCircleQuotient L hsep hV hz (hd.mono hVU) hne' hhol hN
  exact ((hc.congr fun t ht => heq ht).continuousAt (hW.mem_nhds hzW)).continuousWithinAt

end Langlands.Analysis.Meromorphic
