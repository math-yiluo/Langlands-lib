import Langlands.Endoscopy.Weighted.OrbitDeformationProof
import Langlands.Endoscopy.Weighted.IntermediateExpansionProof

/-! # Integrability of the original weights on an orbit chart -/

noncomputable section
open Classical Filter Topology MeasureTheory Module
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e

attribute [local instance] radicalTop radicalMeasurable

/-- Drop unit factors while keeping each occurrence of a logarithm. -/
private lemma drop_padding {Ω : Type} {k : ℕ} (p : Fin k → Option Ω) :
    ∃ (d : ℕ) (q : Fin d → Ω), ∀ v : Ω → ℝ,
      (∏ j, (p j).elim 1 (fun ω => Real.log (v ω))) = ∏ j, Real.log (v (q j)) := by
  induction k with
  | zero => exact ⟨0, Fin.elim0, fun v => by simp⟩
  | succ k ih =>
    obtain ⟨d, q, hq⟩ := ih (fun j => p j.succ)
    cases h : p 0 with
    | none =>
      refine ⟨d, q, fun v => ?_⟩
      rw [Fin.prod_univ_succ, h, hq v]
      simp
    | some ω =>
      refine ⟨d + 1, Fin.cons ω q, fun v => ?_⟩
      rw [Fin.prod_univ_succ, h, hq v, Fin.prod_univ_succ]
      simp

/-- Integrating once preserves the expansion needed at the next variable. -/
private lemma sum_step {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    (c : ι → ℂ) (f : ι → X → ℂ) (g : X → ℂ) (hf : ∀ i, Integrable (f i) μ)
    (hg : ∀ᵐ x ∂μ, g x = ∑ i, c i * f i x) :
    Integrable g μ ∧ (∫ x, g x ∂μ) = ∑ i, c i * ∫ x, f i x ∂μ := by
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => c i * f i x) μ :=
    fun i _ => (hf i).const_mul _
  refine ⟨(integrable_finsetSum _ hi).congr (EventuallyEq.symm hg), ?_⟩
  rw [integral_congr_ae hg, integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ}
  {R : RadicalOrbit F S} (C : OrbitChart.{t,m} R D)

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

private lemma integrable_of_expansion {k : ℕ} {b : Torus F I} {w : C.Weight}
    (h : ∀ p : Fin k → Option C.L.Ω, C.IntegrableAt (C.padded p) b)
    (hw : C.ExpansionAt k w b) : C.IntegrableAt w b := by
  obtain ⟨c, hc⟩ := hw
  let f (p : Fin k → Option C.L.Ω) (y : C.Y) (x : C.X) :=
    fun n => C.pull b y x n * C.padded p b x n
  let g (y : C.Y) (x : C.X) := fun n => C.pull b y x n * w b x n
  have hn : ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, Integrable (g y x) C.du ∧
      (∫ n, g y x n ∂C.du) = ∑ p, c p * ∫ n, f p y x n ∂C.du := by
    filter_upwards [hc, eventually_all.mpr (fun p => (h p).1)] with y hy hi
    filter_upwards [hy, eventually_all.mpr hi] with x hx hj
    apply sum_step c (fun p => f p y x) (g y x) hj
    filter_upwards [hx] with n he
    by_cases hz : C.pull b y x n = 0
    · simp [g, f, hz]
    · simp only [g, f, he hz, Finset.mul_sum, mul_left_comm (C.pull b y x n)]
  have hx : ∀ᵐ y ∂C.dy, Integrable (fun x => ∫ n, g y x n ∂C.du) C.dx ∧
      (∫ x, ∫ n, g y x n ∂C.du ∂C.dx) = ∑ p, c p * ∫ x, ∫ n, f p y x n ∂C.du ∂C.dx := by
    filter_upwards [hn, eventually_all.mpr (fun p => (h p).2.1)] with y hy hi
    exact sum_step c (fun p x => ∫ n, f p y x n ∂C.du) _ hi (hy.mono fun _ h' => h'.2)
  refine ⟨hn.mono fun _ hy => hy.mono fun _ h' => h'.1, hx.mono fun _ hy => hy.1, ?_⟩
  exact (sum_step c (fun p y => ∫ x, ∫ n, f p y x n ∂C.du ∂C.dx) _
    (fun p => (h p).2.2) (hx.mono fun _ hy => hy.2)).1

/-- A single neighborhood works for all weights with expansions of the same length. -/
theorem expansionIntegral : ExpansionIntegralStatement.{t,m} := by
  intro F _ _ _ _ _ I _ S R D C k
  have hi : ∀ᶠ b in 𝓝[positions F S] 1, ∀ p : Fin k → Option C.L.Ω,
      C.IntegrableAt (C.padded p) b := by
    apply eventually_all.mpr
    intro p
    obtain ⟨d, q, hq⟩ := drop_padding p
    have he : C.padded p = C.product q := by
      funext b x n
      simp [OrbitChart.padded, OrbitChart.product, logWeight, hq]
    rw [he]
    exact (orbitProducts F I S R D C d q).2
  filter_upwards [hi] with b hb w hw
  exact integrable_of_expansion C hb hw

/-- The coordinate condition supplies integrability for the signed orbit reduction. -/
theorem chartReduction : ChartReductionStatement.{t,m,e} := by
  intro F _ _ _ _ _ I _ S R D C E _ _ _ Φ a hΦ ha A hA
  have he := intermediateExpansion F I S R D C E Φ a hΦ ha A hA
  have hint : ∀ᶠ b in 𝓝[positions F S] 1, ∀ L, C.IntegrableAt (A.weight L) b := by
    apply eventually_all.mpr
    intro L
    filter_upwards [he, expansionIntegral F I S R D C (finrank ℝ (relativeSpace Φ L.val))]
      with b hb h
    exact h _ (hb L)
  exact ⟨hint, orbitDeformation.2 F I S R D C E Φ a hΦ ha A hA hint⟩

theorem orbitIntegrability : OrbitIntegrabilityStatement.{t,m,e} :=
  ⟨expansionIntegral, intermediateExpansion, chartReduction⟩

end Langlands.Endoscopy.Weighted.Unramified
