import Langlands.Endoscopy.Archimedean.TraceOccurrence

/-! # Smooth twisted tests with a prescribed central character -/

noncomputable section
open MeasureTheory Langlands.RealReductive Langlands.LinearLieGroup
open scoped Manifold ContDiff Pointwise

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe p u v

variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (R : RealReductiveGroup 𝔸 G) {X : Type v} [TopologicalSpace X]
  (B : TwistedSpace G X) (δ : X) (C : Subgroup G) (χ : C →* ℂ)

/-- The chart at `δ` identifies support modulo `C` with containment in
`C * S` for some compact `S`. The representation character on `C` is `χ`. -/
def centralSpace : Submodule ℂ (X → ℂ) where
  carrier := {f |
    (letI := moduleNormedRing 𝔸
     letI := moduleNormedAlgebra 𝔸
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (fun g => f (B.left g δ))) ∧
    (∀ c : C, ∀ x, χ c * f (B.left c.val x) = f x) ∧
    ∃ S : Set G, IsCompact S ∧ Function.support (fun g => f (B.left g δ)) ⊆ (C : Set G) * S}
  zero_mem' := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    exact ⟨contMDiff_const, by simp, ∅, isCompact_empty, by simp⟩
  add_mem' {f g} hf hg := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    obtain ⟨S, hS, hs⟩ := hf.2.2
    obtain ⟨T, hT, ht⟩ := hg.2.2
    refine ⟨hf.1.add hg.1, fun c x => by simp only [Pi.add_apply, mul_add, hf.2.1, hg.2.1],
      S ∪ T, hS.union hT, fun a ha => ?_⟩
    by_cases h : f (B.left a δ) = 0
    · exact Set.mul_subset_mul Set.Subset.rfl Set.subset_union_right
        (ht (show g (B.left a δ) ≠ 0 from fun e => ha (by simp [h, e])))
    · exact Set.mul_subset_mul Set.Subset.rfl Set.subset_union_left (hs h)
  smul_mem' z f hf := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    obtain ⟨S, hS, hs⟩ := hf.2.2
    refine ⟨(contDiff_const_smul z).comp_contMDiff hf.1, fun c x => ?_, S, hS, fun a ha => hs ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (χ c) z, hf.2.1]
    · exact fun e => ha (by simp [show f (B.left a δ) = 0 from e])

/-- Auxiliary tests for the same compact actions as on ordinary tests. -/
def Tests.central (hB : B.IsTopological) : Tests.{u,v} :=
  { Tests.smooth R B hB δ with
    test := centralSpace R B δ C χ
    continuous := by
      intro f hf
      let := moduleNormedRing 𝔸
      let := moduleNormedAlgebra 𝔸
      let := R.expChartedSpace
      have h : Continuous (fun g => f (B.left g δ)) := hf.1.continuous
      let e := B.chartHomeomorph hB δ
      have he : (fun g => f (B.left g δ)) ∘ e.symm = f :=
        funext fun x => congrArg f (e.apply_symm_apply x)
      exact he ▸ h.comp e.symm.continuous }

/-- Weighted central integration preserves the left and right type bounds
and admits a lift preserving all such bounds simultaneously. -/
def CentralTestsStatement : Prop :=
  ∀ {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (R : RealReductiveGroup 𝔸 G)
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
    (δ : X) (C : Subgroup G) [MeasurableSpace C] [BorelSpace C] (μ : Measure C)
    [μ.IsHaarMeasure] (χ : C →* ℂ), C ≤ Subgroup.center G → IsClosed (C : Set G) →
    Continuous χ →
    let A := Tests.smooth R B hB δ
    let D := Tests.central R B δ C χ hB
    ∃ P : A.test →ₗ[ℂ] D.test,
      (∀ f x, (P f).val x = ∫ c : C, χ c * f.val (B.left c.val x) ∂μ) ∧
      (∀ f (Ω : Set A.Types),
        (f.val ∈ typeSum A.left Ω → (P f).val ∈ typeSum D.left Ω) ∧
        (f.val ∈ typeSum A.right Ω → (P f).val ∈ typeSum D.right Ω)) ∧
      ∀ F : D.test, ∃ f : A.test, P f = F ∧ ∀ Ω : Set A.Types,
        (f.val ∈ typeSum A.left Ω ↔ F.val ∈ typeSum D.left Ω) ∧
        (f.val ∈ typeSum A.right Ω ↔ F.val ∈ typeSum D.right Ω)

end Langlands.Endoscopy.Archimedean.CompactTransfer
