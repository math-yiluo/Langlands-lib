import Langlands.Endoscopy.Tempered.RegularCoefficientStatement
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # The regular part of a weighted character identity -/

open scoped Classical Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Filter

universe g h i j v w y z o p k l

/-- Along the normalized charts a weighted character tends to the Fourier
transforms of the regular orbital integrals with their combined coefficients. -/
theorem regularLimit
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {I : Type i} [Fintype I] (π : CharacterFamily.{g,i,v} G I) (c : I → ℂ)
    {Y : Type y} [TopologicalSpace Y] {O : Type o} [Fintype O]
    (A : Expansion.{g,i,y,o,k} G I Y O) (ha : Expands μ π A) (x : SchwartzBruhat Y) :
    Tendsto (fun n => π.weighted μ c (A.chart n x)) atTop
      (𝓝 (∑ r, (∑ a, c a * A.coeff a r) * A.regular r (A.fourier x))) := by
  obtain ⟨hradius, hgap, hexpand⟩ := ha
  have hswap : (∑ r, (∑ a, c a * A.coeff a r) * A.regular r (A.fourier x)) =
      ∑ a, c a * ∑ r, A.coeff a r * A.regular r (A.fourier x) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hswap]
  simp only [CharacterFamily.weighted, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ?_
  have hlow : Tendsto (fun n => ∑ b, A.radius n ^ A.gap b * A.lowerCoeff a b *
      A.lower b (A.fourier x)) atTop (𝓝 0) := by
    have hb (b : A.K) : Tendsto (fun n => A.radius n ^ A.gap b * A.lowerCoeff a b *
        A.lower b (A.fourier x)) atTop (𝓝 0) := by
      simpa only [zero_pow (hgap b).ne', zero_mul] using
        ((hradius.pow (A.gap b)).mul_const (A.lowerCoeff a b)).mul_const (A.lower b (A.fourier x))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun b _ => hb b)
  have h := (tendsto_const_nhds (x := ∑ r, A.coeff a r * A.regular r (A.fourier x))).add hlow
  rw [add_zero] at h
  exact h.congr' ((hexpand a x).mono fun _ e => e.symm)

/-- Extract the coefficient at the chosen Whittaker orbit by comparing the
regular limits, then applying orbital transfer to the Fourier transforms. -/
theorem regularCoefficient : RegularCoefficientStatement.{g,h,i,j,v,w,y,z,o,p,k,l} := by
  intro G _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ ν _
    I _ J _ π σ c t Y _ Z _ O _ P _ A B M L γ Δ r₀ U χ U' χ'
    ha hb ht hli hmw hmw' hgen heq
  obtain ⟨hmatch, hchart, hfourier, horbital⟩ := ht
  have hone (r : P) : (∑ b, t b * B.coeff b r) = 1 := by
    obtain ⟨b, hbg, hu, hbt⟩ := hgen r
    rw [Fintype.sum_eq_single b]
    · rw [hmw', ite_eq_left hbg, mul_one, hbt]
    · intro b' hne
      rw [hmw', ite_eq_right (mt (hu b') hne), mul_zero]
  have hcompare (x : SchwartzBruhat Y) :
      (∑ r, (∑ a, c a * A.coeff a r) * A.regular r (A.fourier x)) =
      ∑ r, (γ * Δ r) * A.regular r (A.fourier x) := by
    obtain ⟨y, hxy⟩ := hmatch x
    have hh : (fun n => σ.weighted ν t (B.chart n y)) =ᶠ[atTop]
        (fun n => π.weighted μ c (A.chart n x)) :=
      (hchart x y hxy).mono fun _ hn => heq _ _ hn
    have he := tendsto_nhds_unique (regularLimit μ π c A ha x)
      ((regularLimit ν σ t B hb y).congr' hh)
    simp only [hone, one_mul] at he
    rw [he, horbital _ _ (hfourier x y hxy)]
    exact Finset.sum_congr rfl fun r _ => by
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (Δ r) γ]
  have hd : (∑ r, (∑ a, c a * A.coeff a r) • (A.regular r).comp A.fourier) =
      ∑ r, (γ * Δ r) • (A.regular r).comp A.fourier := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
      using hcompare x
  have hr := Fintype.linearIndependent_iffₛ.mp hli (fun r => ∑ a, c a * A.coeff a r)
    (fun r => γ * Δ r) hd r₀
  simpa only [hmw, mul_ite, mul_one, mul_zero] using hr

end Langlands.Endoscopy.Tempered
