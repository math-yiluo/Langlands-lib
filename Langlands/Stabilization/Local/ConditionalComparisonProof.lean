import Langlands.Stabilization.Local.ConditionalComparison
import Langlands.Stabilization.Local.WeightedDifferenceProof
import Langlands.Stabilization.Local.ChamberInversionProof

/-! # Comparison using common shifts and elliptic separation -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.LinkPair
open Spectral Chamber Schwartz GMFamily EndoscopicSpectrum

universe u v w r s t e z j k

/-! ### Continuity of continuations on shifted contours -/

section Contours

variable {V : Type e} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- A coroot denominator is a regular function. -/
private theorem denominator_mem_regular (L : List (↥Λ × ℂ)) : denominator L ∈ regular Λ := by
  induction L with
  | nil => exact one_mem _
  | cons p L ih =>
    have h : monomial p.1 ∈ regular Λ := Algebra.subset_adjoin ⟨p.1, rfl⟩
    exact (regular Λ).mul_mem ((regular Λ).sub_mem h ((regular Λ).algebraMap_mem p.2)) ih

/-- A regular function is continuous along every shifted contour. -/
private theorem continuous_regular_contour (ν : V →ₗ[ℝ] ℝ) {f : Torus Λ → ℂ}
    (hf : f ∈ regular Λ) : Continuous (fun t => f (contour ν t)) := by
  change f ∈ Algebra.adjoin ℂ (Set.range (monomial (Λ := Λ))) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨x,rfl⟩ := h
    simp only [contour_monomial]
    exact continuous_const.mul (phase_continuous x)
  | algebraMap => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

/-- A function with a coroot denominator is continuous along every deep contour. -/
private theorem continuous_rational_contour {w ν : V →ₗ[ℝ] ℝ} {L : List (↥Λ × ℂ)}
    {f g : Torus Λ → ℂ} (hg : g ∈ regular Λ)
    (he : ∀ z, denominator L z ≠ 0 → f z * denominator L z = g z)
    (hd : DeepShift w ν L) : Continuous (fun t => f (contour ν t)) := by
  refine ((continuous_regular_contour ν hg).div
    (continuous_regular_contour ν (denominator_mem_regular L)) hd.nonzero).congr fun t => ?_
  exact ((eq_div_iff (hd.nonzero t)).mpr (he _ (hd.nonzero t))).symm

end Contours

/-! ### Common shifts -/

private theorem trace_integrable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Submodule ℝ E} {Λ : AddSubgroup a} (full : FullLattice Λ) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] {F : Torus Λ → ℂ} {K : List (↥Λ × ℂ)} (h : HasPolesIn K F)
    {w ν : a →ₗ[ℝ] ℝ} (hd : DeepShift w ν K) (x : Λ) :
    Integrable (fun t => F (contour ν t) * monomial (-x) (contour ν t)) σ := by
  obtain ⟨g,hg,he⟩ := h
  have := full.compact
  have hm : monomial (-x) ∈ regular Λ := Algebra.subset_adjoin ⟨-x,rfl⟩
  exact ((continuous_rational_contour hg he hd).mul
    (continuous_regular_contour ν hm)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem commonShift : CommonShiftStatement.{e} := by
  intro E _ _ _ R a neg Λ full σ _ _ ω h comp
  obtain ⟨F,G,K,⟨A,ha,hF,vF⟩,⟨B,hb,hG,vG⟩,hk,eq⟩ := comp
  obtain ⟨dir,deep⟩ := chamberInversion a neg
  choose w hw using dir
  have exists_shift (P : parabolics R a) : ∃ ν, DeepShift (w P) ν A ∧
      DeepShift (w P) ν B ∧ DeepShift (w P) ν K := by
    obtain ⟨b,hd⟩ := ((deep A ha).1 P _ (hw P) |>.and
      (((deep B hb).1 P _ (hw P)).and ((deep K hk).1 P _ (hw P)))).exists
    exact ⟨b • w P, hd⟩
  choose ν hd using exists_shift
  have dA : IsDeep w ν A := fun P => ⟨hw P,(hd P).1⟩
  have dB : IsDeep w ν B := fun P => ⟨hw P,(hd P).2.1⟩
  refine ⟨ν, ?_⟩
  suffices chamberCoefficient σ ω ν h = chamberCoefficient σ ω ν F - chamberCoefficient σ ω ν G by
    rw [this, vF w ν dA, vG w ν dB, sub_zero]
  funext x
  simp only [chamberCoefficient, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have he (t : RealTorus Λ) := eq _ ((hd P).2.2.nonzero t)
  simp only [shifted, he, sub_mul]
  rw [integral_sub (trace_integrable full σ hF (hd P).1 x)
    (trace_integrable full σ hG (hd P).2.1 x), mul_sub]

/-! ### Descent and the comparison -/

theorem Descent.cuspidal {L : Type r} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} {D : LinkPair M Γ} {J : Type j} {E : Type e}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C : D.Descent.{u,v,w,r,s,e,j,k} J E) (f : (M ⊤).orb.compact.Q) (i : J) :
    C.ct i (D.difference f) = 0 := by
  rw [difference, LinearMap.sub_apply, map_sub, C.first, C.second, sub_eq_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : Weighted.descentD C.aG (C.aR i) C.aM (C.aL i l) = 0
  · simp only [h, Complex.ofReal_zero, zero_mul]
  · rw [C.lower i l h]

theorem comparison : ComparisonStatement.{u,v,w,r,s,t,e,z,j,k} := by
  intro compact sep L _ _ _ _ M Γ D H _ _ supp hs E _ _ _ R a Λ neg full σ _ _ ω part J C Rep tr
  rintro ⟨reg,trace,detect⟩ stab
  have zero (f : (M ⊤).orb.compact.Q) : D.difference f = 0 := by
    obtain ⟨x,hx⟩ := D.compactDifference compact hs stab f
    have hz : x = 0 := by
      apply sep full σ ω part tr x (fun ρ => reg ρ x)
      · exact fun ρ => commonShift a neg full σ ω _ (trace ρ f x hx)
      · apply detect x
        intro i
        rw [hx]
        exact C.cuspidal f i
    rw [← hx, hz, map_zero]
  constructor
  · exact LinearMap.ext fun f => (sub_eq_zero.mp (show D.θ ⊥ f - D.θE ⊥ f = 0 from zero f)).symm
  · refine funext fun γ => LinearMap.ext fun f => ?_
    have he := D.compactIdentity stab γ f
    rw [zero, map_zero] at he
    exact (sub_eq_zero.mp he).symm

theorem conditionalComparison : ConditionalComparisonStatement.{u,v,w,r,s,t,e,z,j,k} :=
  ⟨commonShift, comparison⟩

end Langlands.Stabilization.Local.LinkPair
