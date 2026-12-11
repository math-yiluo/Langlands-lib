import Langlands.Representation.Archimedean.HarishChandraCharacterConjugation
import Langlands.Representation.RealReductive.SubgroupIntegratedTrace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The finite-index character identity on regular elements -/

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Set Langlands.Analysis
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped ContDiff Manifold InnerProductSpace

namespace Langlands.RealReductive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] (I : ModelWithCorners ℝ E X)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace X G]
  [MeasurableSpace G] (H : Subgroup G)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A character function for an action on a subgroup, tested against the
restrictions of smooth compactly supported functions on the ambient group. -/
def IsSubgroupManifoldTraceFunction [MeasurableSpace H] (μ : Measure H)
    (ρ : H →* (V →L[ℂ] V)) (Θ : H → ℂ) : Prop :=
  ∀ f : ManifoldTestFunction I G,
    Integrable (fun h : H => (f : G → ℂ) h * Θ h) μ ∧
      ∃ T : V →L[ℂ] V, IsTraceClass T ∧
        operatorTrace T = (∫ h : H, (f : G → ℂ) h * Θ h ∂μ) ∧
        ∀ x : V, T x = ∫ h : H, (f : G → ℂ) h • ρ h x ∂μ

variable [IsTopologicalGroup G] [LieGroup I ∞ G] [BorelSpace G] [T2Space G]
  [MeasurableMul G] [FiniteDimensional ℝ E] [SigmaCompactSpace G]
  [H.Normal] [Finite (G ⧸ H)]

/-- Away from the singular set, the sum of the conjugate characters of a
subgroup constituent is a fixed nonzero multiple of the ambient character. -/
theorem exists_sum_conjugates_eq_smul_of_manifoldTrace
    (hH : IsOpen (H : Set G)) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ρ : G →* (V →L[ℂ] V))
    (hU : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (hIrr : IsTopologicallyIrreducible ρ)
    (C : Submodule ℂ V) [CompleteSpace C]
    (hC : ∀ g ∈ H, ∀ x ∈ C, ρ g x ∈ C) (hCne : C ≠ ⊥)
    (σ : H →* (C →L[ℂ] C))
    (hσ : ∀ (h : H) (x : C), ρ (h : G) (x : V) = (σ h x : V))
    {reg : Set G} (hReg : IsOpen reg)
    (hConj : ∀ g x : G, x ∈ reg → g * x * g⁻¹ ∈ reg)
    {Φ : H → ℂ} {Θ : G → ℂ} (hΦc : ContinuousOn Φ (Subtype.val ⁻¹' reg))
    (hΘc : ContinuousOn Θ reg)
    (hΦ : IsSubgroupManifoldTraceFunction I H (μ.comap Subtype.val) σ Φ)
    (hΘ : ∀ f : ManifoldTestFunction I G,
      Integrable (fun g : G => (f : G → ℂ) g * Θ g) μ ∧
        ∃ T : V →L[ℂ] V, IsTraceClass T ∧
          operatorTrace T = (∫ g, (f : G → ℂ) g * Θ g ∂μ) ∧
          ∀ x : V, Integrable (fun g : G => (f : G → ℂ) g • ρ g x) μ ∧
            T x = ∫ g, (f : G → ℂ) g • ρ g x ∂μ) :
    ∃ c : ℂ, 1 ≤ c.re ∧
      ∀ (r : G ⧸ H → G), (∀ q, QuotientGroup.mk (r q) = q) →
        ∀ h : H, (h : G) ∈ reg →
          (∑ᶠ q, Φ ((normalSubgroupConjugation H (r q)).symm h)) = c * Θ h := by
  classical
  let : LocallyCompactSpace X := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace X G
  let ν : Measure H := μ.comap Subtype.val
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hHm := hH.measurableSet
  have hval : MeasurableEmbedding (Subtype.val : H → G) := MeasurableEmbedding.subtype_coe hHm
  obtain ⟨c, hc, hIntegral⟩ :=
    exists_integral_sum_conjugates_eq_smul_trace H hHm μ ρ hU hIrr C hC hCne σ hσ Φ
  refine ⟨c, hc, fun r hr => ?_⟩
  let a (q : G ⧸ H) := (normalSubgroupConjugation H (r q)).symm
  let B (h : H) := ∑ᶠ q, Φ (a q h)
  let A (g : G) := if hg : g ∈ H then B ⟨g, hg⟩ else 0
  let D (g : G) := c * Θ g
  let U := (H : Set G) ∩ reg
  have hOpen : IsOpen U := hH.inter hReg
  have hBc : ContinuousOn B (Subtype.val ⁻¹' reg) := by
    simp only [B, finsum_eq_sum_of_fintype]
    refine continuousOn_finsetSum _ (fun q _ => hΦc.comp (a q).continuous.continuousOn ?_)
    intro h hh
    change (a q h : G) ∈ reg
    simpa only [a, normalSubgroupConjugation_symm_coe, inv_inv] using
      hConj (r q)⁻¹ h hh
  have hAc : ContinuousOn A U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let i (x : U) : H := ⟨x, x.property.1⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have hBi : Continuous (B ∘ i) := continuousOn_univ.mp <|
      hBc.comp hi.continuousOn (fun x _ => x.property.2)
    refine hBi.congr fun x => ?_
    have hx : (x : G) ∈ H := x.property.1
    change B ⟨x, hx⟩ = A x
    simp only [A, dite_eq_left hx]
  have hDc : ContinuousOn D U := continuousOn_const.mul (hΘc.mono inter_subset_right)
  have heq : A =ᵐ[μ.restrict U] D := by
    apply (ae_restrict_iff' hOpen.measurableSet).mpr
    have hAE : ∀ᵐ g ∂μ, g ∈ U → (A - D) g = 0 := by
      apply hOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
        ((hAc.sub hDc).locallyIntegrableOn hOpen.measurableSet)
      intro ψ hψ hψc hψs
      let f : ManifoldTestFunction I G :=
        ⟨fun g => (ψ g : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hψ,
          hψc.comp_left Complex.ofReal_zero⟩
      have hZero (g : G) (hg : g ∉ H) : ψ g = 0 := by
        by_contra hn
        exact hg (hψs (subset_tsupport _ hn)).1
      have hfZero (g : G) (hg : g ∉ H) : (f : G → ℂ) g = 0 := by simp [f, hZero g hg]
      obtain ⟨hIntΘ, T, hTc, hTtr, hTint⟩ := hΘ f
      have hTr (q : G ⧸ H) := hΦ (conjugateManifoldTest I (r q) f)
      have hF (q : G ⧸ H) : Integrable (fun h : H => (f : G → ℂ) h * Φ (a q h)) ν := by
        let b := normalSubgroupConjugation H (r q)
        have hPres := measurePreserving_normalSubgroupConjugation H hHm μ (r q)
        apply (hPres.integrable_comp_emb b.isOpenEmbedding.measurableEmbedding
          (g := fun h : H => (f : G → ℂ) h * Φ (a q h))).mp
        change Integrable (fun h : H => (f : G → ℂ) (b h : G) * Φ (a q (b h))) ν
        simpa only [a, b, Homeomorph.symm_apply_apply,
          normalSubgroupConjugation_coe, conjugateManifoldTest_apply] using (hTr q).1
      have hIntB : Integrable (fun h : H => (f : G → ℂ) h * B h) ν := by
        simp only [B, finsum_eq_sum_of_fintype, Finset.mul_sum]
        exact integrable_finsetSum _ (fun q _ => hF q)
      have hIntD : Integrable (fun h : H => (f : G → ℂ) h * Θ (h : G)) ν := by
        apply (hval.integrable_map_iff (g := fun g : G => (f : G → ℂ) g * Θ g)).mp
        exact (map_comap_subtype_coe hHm μ).symm ▸ hIntΘ.integrableOn
      have hTest :
          (∫ h : H, (f : G → ℂ) h * B h ∂ν) =
            c * ∫ h : H, (f : G → ℂ) h * Θ (h : G) ∂ν := by
        calc
          _ = c * operatorTrace T :=
            hIntegral r hr f hfZero T hTc hTint (fun q => ⟨(hTr q).1, by
              obtain ⟨Tq, _, hTq, hTqi⟩ := (hTr q).2
              exact ⟨Tq, hTq, hTqi⟩⟩)
          _ = _ := by
            rw [hTtr]
            apply congrArg (c * ·)
            exact (setIntegral_eq_integral_of_forall_compl_eq_zero
              (s := (H : Set G)) (f := fun g : G => (f : G → ℂ) g * Θ g)
              (fun g hg => by rw [hfZero g hg, zero_mul])).symm.trans
              (integral_subtype_comap hHm (fun g : G => (f : G → ℂ) g * Θ g)).symm
      have hRestrict :
          (fun h : H => ψ h • (A - D) h) =
            fun h : H => (f : G → ℂ) h * B h - c * ((f : G → ℂ) h * Θ (h : G)) := by
        funext h
        simp only [Pi.sub_apply, A, dite_eq_left h.property, D, Complex.real_smul, f,
          mul_sub]
        rw [mul_left_comm (ψ h : ℂ) c]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := (H : Set G)) (fun g hg => by rw [hZero g hg, zero_smul]),
        ← integral_subtype_comap hHm]
      change (∫ h : H, (fun h : H => ψ h • (A - D) h) h ∂ν) = 0
      rw [hRestrict, integral_sub hIntB (hIntD.const_mul c),
        integral_const_mul, hTest, sub_self]
    exact hAE.mono fun _ hg hmem => sub_eq_zero.mp (hg hmem)
  intro h hh
  simpa only [A, dite_eq_left h.property, D] using
    Measure.eqOn_open_of_ae_eq heq hOpen hAc hDc (x := (h : G)) ⟨h.property, hh⟩

end Langlands.RealReductive
