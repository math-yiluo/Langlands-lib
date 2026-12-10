import Langlands.Covering.KazhdanPatterson.KPWeightedChartProduct
import Langlands.Analysis.Meromorphic.CompactJetParameterContinuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Continuation of products of weighted rank-one charts -/

noncomputable section

open Function MeasureTheory Metric Set TopologicalSpace
open Langlands.Analysis Langlands.TruncatedMellin
open Langlands.Global
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped BigOperators Classical ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

local notation "Places" => ArchimedeanPlaceIndex K
local notation "Scalars" => archimedeanPlaceScalar K
local notation "W" => ℝ × ℝ

/-- The product integral with an amplitude in a complex Banach space. -/
def kpWeightedChartIntegralSMul (v : ι → Places) (u : ι → ℂ) (A : (ι → W) → F) : F :=
  ∫ x : (∀ i, Scalars (v i)), (∏ i, kpRankOneChartWeight (v i) (u i) (x i)) •
    A (fun i => kpRankOneChartCoordinate (v i) (x i)) ∂Measure.pi (fun _ => volume)

omit [NormedSpace ℝ F] [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem integrable_kpWeightedChartIntegralSMul (v : ι → Places) (u : ι → ℂ)
    (hu : ∀ i, 0 < (u i).re) {A : (ι → W) → F} (hA : Continuous A) :
    Integrable (fun x : (∀ i, Scalars (v i)) =>
      (∏ i, kpRankOneChartWeight (v i) (u i) (x i)) •
        A (fun i => kpRankOneChartCoordinate (v i) (x i))) (Measure.pi fun _ => volume) := by
  have hpoint : Measurable (fun x : (∀ i, Scalars (v i)) =>
      fun i => kpRankOneChartCoordinate (v i) (x i)) :=
    Measurable.of_eval (fun i => (measurable_kpRankOneChartCoordinate (v i)).comp
      (measurable_pi_apply i))
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ_pi fun _ : ι => isCompact_kpRankOneChartRectangle) hA.continuousOn
  exact (Integrable.fintype_prod_dep fun i => integrable_kpRankOneChartWeight (v i) (hu i)).smul_bdd B
    (hA.comp_stronglyMeasurable hpoint.stronglyMeasurable).aestronglyMeasurable
    (ae_of_all _ fun x => hB _ (fun i _ => kpRankOneChartCoordinate_mem_rectangle (v i) (x i)))

omit [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] in
/-- Continuous linear scalar tests pass through the weighted integral in the chamber. -/
theorem map_kpWeightedChartIntegralSMul (v : ι → Places) (u : ι → ℂ)
    (hu : ∀ i, 0 < (u i).re) {A : (ι → W) → F} (hA : Continuous A) (L : F →L[ℂ] ℂ) :
    L (kpWeightedChartIntegralSMul v u A) = kpWeightedChartIntegral v u (fun y => L (A y)) := by
  rw [kpWeightedChartIntegralSMul, ← L.integral_comp_comm (integrable_kpWeightedChartIntegralSMul v u hu hA)]
  simp only [map_smul, smul_eq_mul, kpWeightedChartIntegral]

omit [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
private theorem kpWeightedChartIntegralSMul_reindex {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) (v : ι → Places) (u : ι → ℂ) (A : (ι → W) → F) :
    kpWeightedChartIntegralSMul (v ∘ e) (u ∘ e) (fun y => A (y ∘ e.symm)) =
      kpWeightedChartIntegralSMul v u A := by
  let X (i : ι) := Scalars (v i)
  let μ (i : ι) : Measure (X i) := volume
  let ψ := MeasurableEquiv.piCongrLeft X e
  have hψ := measurePreserving_piCongrLeft μ e
  let G (x : ∀ i, X i) :=
    (∏ i, kpRankOneChartWeight (v i) (u i) (x i)) •
      A (fun i => kpRankOneChartCoordinate (v i) (x i))
  change _ = ∫ x, G x ∂Measure.pi μ
  rw [← hψ.integral_comp' G]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have he (i : κ) : ψ x (e i) = x i := Equiv.piCongrLeft_apply_apply X e x i
  have hprod :
      (∏ i, kpRankOneChartWeight ((v ∘ e) i) ((u ∘ e) i) (x i)) =
        ∏ i, kpRankOneChartWeight (v i) (u i) (ψ x i) :=
    Fintype.prod_equiv e _ _ fun i => by rw [he i]; rfl
  have hpoint :
      (fun i => kpRankOneChartCoordinate ((v ∘ e) i) (x i)) ∘ e.symm =
        (fun i => kpRankOneChartCoordinate (v i) (ψ x i)) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact (congrArg (fun k => kpRankOneChartCoordinate (v (e k)) (x k))
      (e.symm_apply_apply i)).trans
      ((congrArg (kpRankOneChartCoordinate (v (e i))) (he i)).symm)
  change _ • A _ = _ • A _
  rw [hprod, hpoint]

private theorem exists_chartCutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (C : Set X) (hC : IsCompact C) :
    ∃ (L : Compacts X) (χ : X → ℝ), ContDiff ℝ ∞ χ ∧ EqOn χ 1 C ∧ EqOn χ 0 (L : Set X)ᶜ := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : X)).mp hC.isBounded
  obtain ⟨χ, hχ, _, hsupport, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_ball (x := (0 : X)) (ε := R)) hC.isClosed hR
  refine ⟨⟨closedBall 0 R, isCompact_closedBall _ _⟩, χ, hχ, fun x hx => (hone x).mp hx, ?_⟩
  intro x hx
  apply notMem_support.mp
  rw [hsupport]
  exact fun h => hx (ball_subset_closedBall h)

private def kpRankOneMellinScale : Places → ℂ → ℂ
  | .inl _, u => u
  | .inr _, u => 2 * u

private theorem differentiable_kpRankOneMellinScale (v : Places) :
    Differentiable ℂ (kpRankOneMellinScale v) := by
  cases v with
  | inl v => exact differentiable_id
  | inr v => exact differentiable_id.const_mul 2

private theorem kpRankOneMellinScale_re_pos (v : Places) (u : ℂ) (hu : 0 < u.re) :
    0 < (kpRankOneMellinScale v u).re := by
  cases v with
  | inl v => exact hu
  | inr v => change 0 < (2 * u).re; simpa using hu

omit [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] in
private theorem hasCompactJetIntegralContinuation_kpRankOneChart
    (v : Places) (L : Compacts W) (N : ℕ) {u : Z → ℂ} (hu : Differentiable ℂ u)
    {U C : Set Z} (hU : ∀ z ∈ U, -((N + 1 : ℕ) : ℝ) < (kpRankOneMellinScale v (u z)).re)
    (hC : ∀ z ∈ C, 0 < (u z).re) :
    HasCompactJetIntegralContinuation F L (N + 2) volume (kpRankOneChartCoordinate v)
      (fun z => kpRankOneChartWeight v (u z)) (fun z => denominator (N + 1) (kpRankOneMellinScale v (u z))) U C := by
  suffices h : HasCompactJetIntegralContinuation F L (N + 2) volume (kpRankOneChartCoordinate v)
      (kpRankOneChartWeight v) (fun s => denominator (N + 1) (kpRankOneMellinScale v s))
      {s | -((N + 1 : ℕ) : ℝ) < (kpRankOneMellinScale v s).re} {s | 0 < s.re} by
    obtain ⟨T, hT, hspec⟩ := h
    exact ⟨T ∘ u, hT.comp hu.differentiableOn hU, fun z hz => hspec (u z) (hC z hz)⟩
  cases v with
  | inl v =>
    exact hasCompactJetIntegralContinuation_cotangent L (N + 2) N (by omega)
      (B := fun θ => (θ, (0 : ℝ))) (contDiff_id.prodMk contDiff_const)
  | inr v =>
    refine hasCompactJetIntegralContinuation_polar L (N + 2) N (by omega)
      (B := fun z => (Real.arcsin z.1, z.2)) (Real.continuous_arcsin.comp continuous_fst
        |>.prodMk continuous_snd) ?_
    apply (Real.contDiffOn_arcsin.comp contDiff_fst.contDiffOn ?_).prodMk contDiff_snd.contDiffOn
    intro x hx
    have h₁ : -1 < x.1 := hx.1.1
    have h₂ : x.1 < 1 := hx.1.2
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨h₁.ne', h₂.ne⟩

private theorem exists_differentiableOn_cleared_integral_fin [FiniteDimensional ℝ Z]
    {m : ℕ} (v : Fin m → Places) (u : Fin m → Z → ℂ) (hu : ∀ i, Differentiable ℂ (u i))
    {z₀ : Z} {R : ℝ} {C : Set Z} (hC : IsOpen C) (hCsub : C ⊆ ball z₀ R)
    (hne : C.Nonempty) (hpos : ∀ i z, z ∈ C → 0 < (u i z).re)
    {A : (Fin m → W) × Z → F} (hA : ContDiff ℝ ∞ A)
    (hAz : ∀ a, DifferentiableOn ℂ (fun z => A (a, z)) (ball z₀ R)) :
    ∃ (d : Z → ℂ) (B : Z → F), Differentiable ℂ d ∧ (∀ z ∈ C, d z ≠ 0) ∧
      DifferentiableOn ℂ B (ball z₀ R) ∧
      ∀ z ∈ C, B z = d z • kpWeightedChartIntegralSMul v (fun i => u i z) (fun a => A (a, z)) := by
  let U := ball z₀ R
  let effective (i : Fin m) (z : Z) := kpRankOneMellinScale (v i) (u i z)
  have he (i : Fin m) : Differentiable ℂ (effective i) :=
    (differentiable_kpRankOneMellinScale (v i)).comp (hu i)
  have hbound (i : Fin m) : ∃ N : ℕ, ∀ z ∈ U, -((N + 1 : ℕ) : ℝ) < (effective i z).re := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn (he i).continuous.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, fun z hz => ?_⟩
    have hn := hB z (ball_subset_closedBall hz)
    have hnorm := Complex.abs_re_le_norm (effective i z)
    rw [Nat.cast_add, Nat.cast_one]
    linarith [neg_abs_le (effective i z).re]
  choose N hN using hbound
  let δ (i : Fin m) (z : Z) := denominator (N i + 1) (effective i z)
  have hδ (i : Fin m) : Differentiable ℂ (δ i) := by
    have hpoly : Differentiable ℂ (denominator (N i + 1)) := by
      unfold denominator
      exact Differentiable.fun_finsetProd (u := Finset.univ) (fun j _ =>
        differentiable_id.add_const (Fin.val j : ℂ))
    exact hpoly.comp (he i)
  have hδ₀ (i : Fin m) (z : Z) (hz : z ∈ C) : δ i z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hp := kpRankOneMellinScale_re_pos (v i) (u i z) (hpos i z hz)
    have hj : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    intro hz'
    have hr := congrArg Complex.re hz'
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith
  obtain ⟨L, χ, hχ, hχone, hχzero⟩ := exists_chartCutoff kpRankOneChartRectangle isCompact_kpRankOneChartRectangle
  obtain ⟨LZ, χZ, hχZ, hχZone, hχZzero⟩ := exists_chartCutoff (closedBall z₀ R) (isCompact_closedBall _ _)
  let Ac (p : (Fin m → W) × Z) := χZ p.2 • ((∏ i, χ (p.1 i)) • A p)
  have hAc : ContDiff ℝ ∞ Ac :=
    (hχZ.comp contDiff_snd).smul ((contDiff_prod fun i _ =>
      hχ.comp ((contDiff_apply ℝ (fun _ : Fin m => W) i).comp contDiff_fst)).smul hA)
  have hAcz (a : Fin m → W) : DifferentiableOn ℂ (fun z => Ac (a, z)) U := by
    refine ((hAz a).const_smul (∏ i, χ (a i))).congr ?_
    intro z hz
    change χZ z • ((∏ i, χ (a i)) • A (a, z)) = _
    rw [hχZone (ball_subset_closedBall hz), Pi.one_apply, one_smul]
    rfl
  have hAcZ (a : Fin m → W) (z : Z) (hz : z ∉ (LZ : Set Z)) : Ac (a, z) = 0 := by
    simp [Ac, hχZzero hz]
  have hAcL (a : Fin m → W) (z : Z) (i : Fin m) (hi : a i ∉ (L : Set W)) :
      Ac (a, z) = 0 := by
    have h : (∏ i, χ (a i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hχzero hi)
    simp [Ac, h]
  have hT (i : Fin m) (G : Type _) [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
      [SMulCommClass ℝ ℂ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G] :
      HasCompactJetIntegralContinuation G L (N i + 2) volume (kpRankOneChartCoordinate (v i))
        (fun z => kpRankOneChartWeight (v i) (u i z)) (δ i) U C :=
    hasCompactJetIntegralContinuation_kpRankOneChart (v i) L (N i) (hu i) (hN i) (hpos i)
  have hne' := hne.mono (show C ⊆ U ∩ C from subset_inter hCsub Subset.rfl)
  have hw (i : Fin m) (z : Z) (hz : z ∈ C) := integrable_kpRankOneChartWeight (v i) (hpos i z hz)
  obtain ⟨B, hB, hBC⟩ := exists_differentiableOn_cleared_integral_pi_of_parameter
    (fun _ => volume) (fun _ => L) (fun i => N i + 2) (fun i => kpRankOneChartCoordinate (v i))
    (fun i => measurable_kpRankOneChartCoordinate (v i)) (fun i z => kpRankOneChartWeight (v i) (u i z))
    δ isOpen_ball (convex_ball z₀ R).isPreconnected hC hne' hw hT LZ hAc hAcz hAcZ hAcL
  have hd : Differentiable ℂ (fun z => ∏ i, δ i z) := fun z =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := δ) (fun i _ =>
      (hδ i z).hasFDerivAt)).differentiableAt
  refine ⟨fun z => ∏ i, δ i z, B,
    hd,
    fun z hz => Finset.prod_ne_zero_iff.mpr (fun i _ => hδ₀ i z hz), hB, fun z hz => ?_⟩
  rw [hBC z hz, kpWeightedChartIntegralSMul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  let y (i : Fin m) := kpRankOneChartCoordinate (v i) (x i)
  have hy : (∏ i, χ (y i)) = 1 := Finset.prod_eq_one fun i _ =>
    hχone (kpRankOneChartCoordinate_mem_rectangle (v i) (x i))
  change _ • (χZ z • ((∏ i, χ (y i)) • A (y, z))) = _ • A (y, z)
  rw [hy, hχZone (ball_subset_closedBall (hCsub hz)), Pi.one_apply, one_smul, one_smul]

/-- Clear the Mellin denominators on a bounded ball. On the open convergence
patch, the holomorphic continuation agrees with the cleared weighted integral.
The multiplier is nonzero on that patch. -/
theorem exists_differentiableOn_cleared_kpWeightedChartIntegral [FiniteDimensional ℝ Z]
    (v : ι → Places) (u : ι → Z → ℂ) (hu : ∀ i, Differentiable ℂ (u i))
    {z₀ : Z} {R : ℝ} {C : Set Z} (hC : IsOpen C) (hCsub : C ⊆ ball z₀ R)
    (hne : C.Nonempty) (hpos : ∀ i z, z ∈ C → 0 < (u i z).re)
    {A : (ι → W) × Z → F} (hA : ContDiff ℝ ∞ A)
    (hAz : ∀ a, DifferentiableOn ℂ (fun z => A (a, z)) (ball z₀ R)) :
    ∃ (d : Z → ℂ) (B : Z → F), Differentiable ℂ d ∧ (∀ z ∈ C, d z ≠ 0) ∧
      DifferentiableOn ℂ B (ball z₀ R) ∧
      ∀ z ∈ C, B z = d z • kpWeightedChartIntegralSMul v (fun i => u i z) (fun a => A (a, z)) := by
  let e := (Fintype.equivFin ι).symm
  let A' (a : (Fin (Fintype.card ι) → W) × Z) := A (a.1 ∘ e.symm, a.2)
  have hAr : ContDiff ℝ ∞ A' := hA.comp
    ((contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin (Fintype.card ι) => W) (e.symm i)).comp
      contDiff_fst).prodMk contDiff_snd)
  obtain ⟨d, B, hd, hd₀, hB, hEq⟩ := exists_differentiableOn_cleared_integral_fin
    (v ∘ e) (u ∘ e) (fun i => hu (e i)) hC hCsub hne (fun i => hpos (e i)) hAr (fun a => hAz (a ∘ e.symm))
  refine ⟨d, B, hd, hd₀, hB, fun z hz => ?_⟩
  exact (hEq z hz).trans (congrArg (d z • ·) (kpWeightedChartIntegralSMul_reindex e v
    (fun i => u i z) (fun a => A (a, z))))

end Langlands.KazhdanPatterson
