import Langlands.Representation.Unitary.CompactProductOccurrenceStatement
import Langlands.Representation.Unitary.InvariantSubspaceDiscreteDecompositionProof
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A factor of a compact-convolution product action contains an irreducible summand -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported Topology NNReal ENNReal

namespace Langlands.Analysis

universe uG uD uE

section Approximation

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A symmetric convolution against a compact continuous weight can detect any nonzero vector. -/
private theorem exists_symmetric_convolution (μ : Measure G) [μ.IsHaarMeasure]
    (π : G →* (E →L[ℂ] E)) (hi : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hc : ∀ x, Continuous (fun g => π g x)) (x : E) (hx : x ≠ 0) :
    ∃ (f : C_c(G, ℂ)) (hf : Integrable f μ),
      let T := integratedIsometricAction μ π
        (fun g => (LinearMap.norm_map_iff_inner_map_map (π g)).2 (hi g))
        (fun y => (hc y).stronglyMeasurable.aestronglyMeasurable) f hf
      T.IsSymmetric ∧ T x ≠ 0 := by
  obtain ⟨f, hf, hprops, -, hsymm, htend, -⟩ := rightHaarHermitianApproximation μ π hi hc
  let T (n : ℕ) := integratedIsometricAction μ.inv π
    (fun g => (LinearMap.norm_map_iff_inner_map_map (π g)).2 (hi g))
    (fun y => (hc y).stronglyMeasurable.aestronglyMeasurable)
    (fun g => (f n g : ℂ)) (hf n).ofReal
  obtain ⟨n, hn⟩ : ∃ n, T n x ≠ 0 := by
    by_contra! h
    have ht : Tendsto (fun n => T n x) atTop (𝓝 x) := htend x
    simp only [h] at ht
    exact hx (tendsto_nhds_unique ht tendsto_const_nhds)
  let k : C_c(G, ℂ) :=
    { toFun := fun g => (((modularCharacter g : ℝ≥0) : ℝ) : ℂ) * (f n g : ℂ)
      continuous_toFun :=
        (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
          Langlands.Haar.continuous_modularCharacter_of_locallyCompact)).mul
          (Complex.continuous_ofReal.comp (hprops n).1)
      hasCompactSupport' := ((hprops n).2.1.comp_left Complex.ofReal_zero).mul_left }
  let hk := k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport (μ := μ)
  have heq : T n = integratedIsometricAction μ π
      (fun g => (LinearMap.norm_map_iff_inner_map_map (π g)).2 (hi g))
      (fun y => (hc y).stronglyMeasurable.aestronglyMeasurable) k hk := by
    ext1 y
    simp only [T, integratedIsometricAction_apply]
    rw [(Langlands.Haar.haarInversionDensity G μ).1, integral_withDensity_eq_integral_smul
      Langlands.Haar.continuous_modularCharacter_of_locallyCompact.measurable]
    apply integral_congr_ae
    filter_upwards [] with g
    change ((modularCharacter g : ℝ≥0) : ℝ) • ((f n g : ℂ) • π g y) =
      ((((modularCharacter g : ℝ≥0) : ℝ) : ℂ) * (f n g : ℂ)) • π g y
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rfl
  exact ⟨k, hk, heq ▸ (hsymm n).1, heq ▸ hn⟩

end Approximation

/-- Integrating a unitary action commutes with any bounded map intertwining its orbits. -/
theorem commute_integratedIsometricAction
    {G : Type uG} [Group G] [MeasurableSpace G]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) (π : G →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
    (f : G → ℂ) (hf : Integrable f μ) (Y : E →L[ℂ] E)
    (hY : ∀ g, Commute Y (π g)) : Commute Y (integratedIsometricAction μ π hn hm f hf) := by
  apply ContinuousLinearMap.ext
  intro x
  change Y (∫ g, f g • π g x ∂μ) = ∫ g, f g • π g (Y x) ∂μ
  rw [← Y.integral_comp_comm (isometricActionIntegrand_integrable μ π hn hm f hf x)]
  apply integral_congr_ae
  filter_upwards [] with g
  rw [map_smul]
  exact congrArg (f g • ·) (congrArg (fun T : E →L[ℂ] E => T x) (hY g).eq)

/-- Compact products of convolutions force an irreducible occurrence on the first factor. -/
theorem compactProductOccurrence : CompactProductOccurrenceStatement.{uG, uD, uE} := by
  classical
  intro G _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ E _ _ _ _ μ _ ν _ σ τ hσ hτ hσc hτc hcomm hcompact
  let σf (f : C_c(G, ℂ)) (hf : Integrable f μ) := integratedIsometricAction μ σ
    (fun g => (LinearMap.norm_map_iff_inner_map_map (σ g)).2 (hσ g))
    (fun x => (hσc x).stronglyMeasurable.aestronglyMeasurable) f hf
  let τb (b : C_c(D, ℂ)) (hb : Integrable b ν) := integratedIsometricAction ν τ
    (fun d => (LinearMap.norm_map_iff_inner_map_map (τ d)).2 (hτ d))
    (fun x => (hτc x).stronglyMeasurable.aestronglyMeasurable) b hb
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨b, hb, hBs, hBx⟩ := exists_symmetric_convolution ν τ hτ hτc x hx
  let B := τb b hb
  change B x ≠ 0 at hBx
  obtain ⟨a, ha, hAs, hABx⟩ := exists_symmetric_convolution μ σ hσ hσc (B x) hBx
  let A := σf a ha
  change A.IsSymmetric at hAs
  change B.IsSymmetric at hBs
  let K := A * B
  have hBσ (g : G) : Commute B (σ g) :=
    (commute_integratedIsometricAction ν τ _ _ b hb (σ g) (hcomm g)).symm
  have hBA : Commute B A := commute_integratedIsometricAction μ σ _ _ a ha B hBσ
  have hBK : Commute B K := hBA.mul_right (Commute.refl B)
  have hKs : K.IsSymmetric := by
    intro y z
    change inner ℂ (A (B y)) z = inner ℂ y (A (B z))
    calc
      inner ℂ (A (B y)) z = inner ℂ (B y) (A z) := hAs (B y) z
      _ = inner ℂ y (B (A z)) := hBs y (A z)
      _ = inner ℂ y (A (B z)) :=
        congrArg (inner ℂ y) (congrArg (fun T : E →L[ℂ] E => T z) hBA.eq)
  have hKc : IsCompactOperator K := hcompact a ha b hb
  have hK0 : K ≠ 0 := fun h => hABx (congrArg (fun T : E →L[ℂ] E => T x) h)
  obtain ⟨l, hl, hl0⟩ : ∃ l : ℂ, Module.End.HasEigenvalue K.toLinearMap l ∧ l ≠ 0 := by
    by_contra! h
    exact hK0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hKc hKs).mp h)
  let L := Module.End.eigenspace K.toLinearMap l
  let : FiniteDimensional ℂ L := ContinuousLinearMap.finite_dimensional_eigenspace hKc l hl0
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl
  have hBL : ∀ y ∈ L, B y ∈ L := by
    intro y hy
    have hy' : K y = l • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    change K (B y) = l • B y
    have h : K (B y) = B (K y) := congrArg (fun T : E →L[ℂ] E => T y) hBK.eq.symm
    rw [h, hy', map_smul]
  let BL : Module.End ℂ L := B.toLinearMap.restrict hBL
  obtain ⟨c, hc⟩ := BL.exists_eigenvalue
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  have hzB : B z = c • (z : E) := congrArg Subtype.val hz.apply_eq_smul
  have hz0 : (z : E) ≠ 0 := fun h => hz.2 (Subtype.ext h)
  have hc0 : c ≠ 0 := by
    intro h
    have hzK : A (B z) = l • (z : E) := Module.End.mem_eigenspace_iff.mp z.property
    rw [hzB, h, zero_smul, map_zero] at hzK
    exact hz0 ((smul_eq_zero.mp hzK.symm).resolve_left hl0)
  let V := Module.End.eigenspace B.toLinearMap c
  have hV0 : V ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨z, Module.End.mem_eigenspace_iff.mpr hzB, hz0⟩
  have hVc : IsClosed (V : Set E) := by
    rw [show V = (B - c • ContinuousLinearMap.id ℂ E).ker by
      change Module.End.eigenspace B.toLinearMap c = _
      rw [Module.End.eigenspace_def]
      rfl]
    exact
      (B - c • ContinuousLinearMap.id ℂ E).isClosed_ker
  have hVi (g : G) (y : E) (hy : y ∈ V) : σ g y ∈ V := by
    have hy' : B y = c • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    change B (σ g y) = c • σ g y
    have h : B (σ g y) = σ g (B y) := congrArg (fun T : E →L[ℂ] E => T y) (hBσ g).eq
    rw [h, hy', map_smul]
  have hCV (f : C_c(G, ℂ)) (hf : Integrable f μ) :
      IsCompactOperator ((σf f hf).comp V.subtypeL) := by
    have heq : ((σf f hf).comp B).comp V.subtypeL = c • ((σf f hf).comp V.subtypeL) := by
      ext1 y
      have hy : B y = c • (y : E) := Module.End.mem_eigenspace_iff.mp y.2
      change σf f hf (B y) = c • σf f hf y
      rw [hy, map_smul]
    have h := ((hcompact f hf b hb).comp_clm V.subtypeL)
    change IsCompactOperator (((σf f hf).comp B).comp V.subtypeL) at h
    rw [heq] at h
    have h' := h.smul c⁻¹
    change IsCompactOperator (⇑(c⁻¹ • (c • ((σf f hf).comp V.subtypeL)))) at h'
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h'
  obtain ⟨𝒜, hgood, -, hspan, -⟩ :=
    invariantSubspaceDiscreteDecomposition μ σ hσ hσc V hVc hVi hCV
  obtain ⟨W, hW⟩ : 𝒜.Nonempty := by
    by_contra! h
    have hbot : IsClosed ((⊥ : Submodule ℂ E) : Set E) := by
      convert (isClosed_singleton (x := (0 : E))) using 1
    rw [h, sSup_empty, hbot.submodule_topologicalClosure_eq] at hspan
    exact hV0 hspan.symm
  exact ⟨W, (hgood W hW).2⟩

end Langlands.Analysis
