import Langlands.Endoscopy.Weighted.OrbitAssembly
import Langlands.Endoscopy.Weighted.ExtremalHeightsProof
import Langlands.Endoscopy.Weighted.OrbitDeformationReduction
import Langlands.Endoscopy.Weighted.LeviWeightProof

/-! # Finite sums of orbital integrals with modified weights: proofs -/

noncomputable section
open Classical Filter Topology MeasureTheory
open Langlands.Endoscopy.Weighted.LogGerm Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e

attribute [local instance] radicalTop radicalMeasurable

section Triple

variable {X N Y : Type*} [MeasurableSpace X] [MeasurableSpace N] [MeasurableSpace Y]
  {dx : Measure X} {du : Measure N} {dy : Measure Y}

/-- Successive integrability passes to a function equal almost everywhere in
each variable, from the outside in. -/
theorem Successive.congr {f g : Y → X → N → ℂ} (hf : Successive dy dx du f)
    (h : ∀ᵐ y ∂dy, ∀ᵐ x ∂dx, ∀ᵐ n ∂du, f y x n = g y x n) : Successive dy dx du g := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1, h] with y hy hy'
    filter_upwards [hy, hy'] with x hx hx'
    exact hx.congr hx'
  · filter_upwards [h2, h] with y hy hy'
    refine hy.congr ?_
    filter_upwards [hy'] with x hx
    exact integral_congr_ae hx
  · refine h3.congr ?_
    filter_upwards [h] with y hy
    refine integral_congr_ae ?_
    filter_upwards [hy] with x hx
    exact integral_congr_ae hx

/-- Successive integrability of a finite sum of successively integrable functions. -/
theorem Successive.sum {T : Type*} [Fintype T] {f : T → Y → X → N → ℂ}
    (hf : ∀ i, Successive dy dx du (f i)) :
    Successive dy dx du (fun y x n => ∑ i, f i y x n) := by
  have h1 : ∀ᵐ y ∂dy, ∀ᵐ x ∂dx, ∀ i, Integrable (f i y x) du := by
    filter_upwards [eventually_all.2 fun i => (hf i).1] with y hy
    exact eventually_all.2 hy
  have h2 : ∀ᵐ y ∂dy, ∀ i, Integrable (fun x => ∫ n, f i y x n ∂du) dx :=
    eventually_all.2 fun i => (hf i).2.1
  have hin : ∀ᵐ y ∂dy, ∀ᵐ x ∂dx,
      ∫ n, ∑ i, f i y x n ∂du = ∑ i, ∫ n, f i y x n ∂du := by
    filter_upwards [h1] with y hy
    filter_upwards [hy] with x hx
    exact integral_finsetSum _ fun i _ => hx i
  have hmid : ∀ᵐ y ∂dy,
      ∫ x, ∫ n, ∑ i, f i y x n ∂du ∂dx = ∑ i, ∫ x, ∫ n, f i y x n ∂du ∂dx := by
    filter_upwards [hin, h2] with y hy hy'
    rw [← integral_finsetSum _ fun i _ => hy' i]
    exact integral_congr_ae hy
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with y hy
    filter_upwards [hy] with x hx
    exact integrable_finsetSum _ fun i _ => hx i
  · filter_upwards [h2, hin] with y hy hy'
    refine (integrable_finsetSum Finset.univ fun i _ => hy i).congr ?_
    filter_upwards [hy'] with x hx
    exact hx.symm
  · refine (integrable_finsetSum Finset.univ fun i _ => (hf i).2.2).congr ?_
    filter_upwards [hmid] with y hy
    exact hy.symm

end Triple

namespace LogChart

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F] {D D' : ℕ}

/-- The same chart, regarded under a weaker bound on the degree. -/
def raise (L : LogChart F D) (h : D ≤ D') : LogChart F D' where
  J := L.J
  «ι» := L.ι
  Ω := L.Ω
  κ := L.κ
  «μ» := L.μ
  K := L.K
  compact := L.compact
  «φ» := L.φ
  measurable := L.measurable
  bounded := L.bounded
  absolute := L.absolute
  P := L.P
  degree := fun b ω k => (L.degree b ω k).trans h

end LogChart

/-- Compact terms of a given degree bound are compact terms of every larger bound. -/
theorem compactTerms_mono {F : Type t} [NontriviallyNormedField F] [MeasurableSpace F]
    {I : Type} {D D' : ℕ} (h : D ≤ D') :
    compactTerms.{t,m} F I D ⊆ compactTerms.{t,m} F I D' := by
  rintro f ⟨L, j, Y, tY, cY, mY, oY, ν, hν, u, hnv, hloc, rfl⟩
  exact ⟨L.raise h, j, Y, tY, cY, mY, oY, ν, hν, u, hnv, hloc, rfl⟩

/-- Multiply the pointwise signed Levi formula by the pulled back test and
integrate it successively, keeping the coefficients outside. -/
theorem correctedComparison : CorrectedComparisonStatement.{t,m,e} := by
  intro F _ _ _ _ _ I _ S R D C E _ _ _ Φ a hΦ ha A v hv hint
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  unfold OrbitChart.LeviData.Corrects at hv
  have hpoint : ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du,
      ∑ L, (A.coefficient L).value b * (C.pull b y x n * A.weight L b x n) =
        C.pull b y x n * v b x n := by
    filter_upwards [hv] with b hb
    filter_upwards [hb] with y hy
    filter_upwards [hy] with x hx
    filter_upwards [hx] with n hn
    by_cases h0 : C.pull b y x n = 0
    · simp [h0]
    obtain ⟨H, hH, hG, hval⟩ := hn h0
    have hsl := signedLevi.{e,t} E Φ a hΦ ha H hH (fun L => A.G L b x n) hG A.Ω I A.α A.roots
      A.χ A.c S A.allowed F b
    rw [hval, hsl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp only [OrbitChart.LeviData.weight, OrbitChart.LeviData.coefficient]
    ring
  have hl : ∀ᶠ b in 𝓝[positions F S] 1, ∀ L, Successive C.dy C.dx C.du
      (fun y x n => (A.coefficient L).value b * (C.pull b y x n * A.weight L b x n)) := by
    filter_upwards [hint] with b hb L
    exact ((C.integrableAt_iff _ b).1 (hb L)).const_mul _
  refine ⟨?_, ?_⟩
  · filter_upwards [hpoint, hl] with b hb hlb
    exact (C.integrableAt_iff v b).2 ((Successive.sum hlb).congr hb)
  · refine eventually_nhdsWithin_iff.mp ?_
    filter_upwards [hpoint, hl] with b hb hlb
    calc C.orbital v b
        = R.factor b * ∫ y, ∫ x, ∫ n, C.pull b y x n * v b x n ∂C.du ∂C.dx ∂C.dy :=
          OrbitChart.orbital_apply _ _ _
      _ = R.factor b * ∫ y, ∫ x, ∫ n, ∑ L, (A.coefficient L).value b *
            (C.pull b y x n * A.weight L b x n) ∂C.du ∂C.dx ∂C.dy := by
          rw [triple_congr hb]
      _ = A.deformation b := by
          rw [triple_sum _ hlb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [OrbitChart.orbital_apply, triple_const_mul]
          ring

/-- Each corrected term has a compact expression by the extremal limit and the
first comparison; degree bounds are raised to a common value along the span. -/
theorem assemblyLimit : AssemblyLimitStatement.{t,m,e} := by
  intro F _ _ _ _ _ I _ S hsep f hf
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have hne : (𝓝[positions F S] (1 : Torus F I)).NeBot := by
    refine ⟨fun hbot => one_ne_zero (hsep 1 0 (Submodule.zero_mem _) ?_)⟩
    have h0 : ∀ᶠ _ in 𝓝[positions F S] (1 : Torus F I), (1 : ℂ) = 0 := by
      rw [hbot]
      exact Filter.eventually_bot
    exact eventually_nhdsWithin_iff.mp h0
  obtain ⟨h, hh, hfh⟩ := hf
  have hspan : ∃ D : ℕ, ∃ g ∈ Submodule.span ℂ (compactTerms.{t,m} F I D),
      h =ᶠ[𝓝[positions F S] 1] g := by
    clear hfh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨R, D, C, E, _, _, _, Φ, a, A, V, w, v, hK, hΦ, ha, hrea, hden, hbd, hv, rfl⟩ := hh
      obtain ⟨hint, hz, -⟩ :=
        extremalLimit.{t,m,e} F I S hsep R D C hK E Φ a hΦ ha A V w hrea hden hbd
      obtain ⟨-, hgen⟩ := correctedComparison.{t,m,e} F I S R D C E Φ a hΦ ha A v hv hint
      obtain ⟨D', g, hg, hdg, -⟩ := hz
      have e₁ : C.orbital v =ᶠ[𝓝[positions F S] 1] A.deformation :=
        eventually_nhdsWithin_iff.mpr hgen
      have e₂ : A.deformation =ᶠ[𝓝[positions F S] 1] g := eventually_nhdsWithin_iff.mpr hdg
      exact ⟨D', g, hg, e₁.trans e₂⟩
    | zero => exact ⟨0, 0, zero_mem _, EventuallyEq.rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨D₁, u, hu, hau⟩ := ha
      obtain ⟨D₂, v, hv, hbv⟩ := hb
      exact ⟨max D₁ D₂, u + v,
        add_mem (Submodule.span_mono (compactTerms_mono (le_max_left _ _)) hu)
          (Submodule.span_mono (compactTerms_mono (le_max_right _ _)) hv), hau.add hbv⟩
    | smul c a _ ha =>
      obtain ⟨D, u, hu, hau⟩ := ha
      exact ⟨D, c • u, Submodule.smul_mem _ c hu, hau.const_smul c⟩
  obtain ⟨D, g, hg, hhg⟩ := hspan
  have he : f =ᶠ[𝓝[positions F S] 1] h := eventually_nhdsWithin_iff.mpr hfh
  have hv : CompactValue.{t,m} S f (g 1) :=
    ⟨D, g, hg, eventually_nhdsWithin_iff.mp (he.trans hhg), rfl⟩
  have ht := (compactValue_of compactTermsReduction splitRadius logCharts.{0,0,t}.2.1
    F I S f _ hv).1
  exact ht.limUnder_eq.symm ▸ And.intro hv ht

/-- The comparison of a single modified weight with the signed Levi deformation
and the compact realization of the limit of a generic linear combination. -/
theorem orbitAssembly : OrbitAssemblyStatement.{t,m,e} :=
  ⟨correctedComparison, assemblyLimit⟩

end Langlands.Endoscopy.Weighted.Unramified
