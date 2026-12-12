import Langlands.Representation.RealReductive.CompactTranslateCentralEquations
import Langlands.Representation.RealReductive.EnvelopingCenterLaplacian

/-! # A Laplacian equation for compact translates -/

noncomputable section

open Set UniversalEnvelopingAlgebra
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {f : G → ℂ}

local instance compactLaplacianNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance compactLaplacianNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance compactLaplacianExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "W" => compactTranslateSpace R f
local notation "S" => R.smoothScalarFunctions
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "D" => R.smoothScalarRightEnveloping

variable (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)

local notation "B" => compactTranslateSmoothInclusion (R := R) (f := f) hf

/-- The span of the central orbits of the smooth compact translates of `f`. -/
def compactTranslateCentralSpan : Submodule ℂ S :=
  Submodule.span ℂ (Set.range fun zw : R.envelopingCenter × W => D (zw.1 : U) (B zw.2))

private theorem rightDerivative_compactTranslateSmoothInclusion
    [FiniteDimensional ℂ W] (X : R.realKAlgebra) (w : W) :
    R.smoothScalarRightDerivative (X : R.lieAlgebra) (B w) =
      B (compactTranslateRightDerivative hf X w) := by
  apply Subtype.ext
  funext g
  exact (R.hasDerivAt_smoothScalarRightDerivative (X : R.lieAlgebra) (B w) g).unique
    (hasDerivAt_compactTranslateRight_apply hf X w g)

/-- Every compact translate lies in a finite-dimensional subspace of smooth functions
preserved by the sum-of-squares Laplacian. -/
theorem exists_finiteDimensional_laplacianStable_compactTranslates
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0)
    (s : Fin N → ℝ)
    (hs : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra)) :
    ∃ V : Submodule ℂ S, FiniteDimensional ℂ V ∧ (∀ w : W, B w ∈ V) ∧
      ∀ p ∈ V, R.laplacian R.smoothScalarRightLieAction Y p ∈ V := by
  classical
  let : FiniteDimensional ℂ W := hK
  let I := (compactTranslateSmoothAnnihilator hf).restrictScalars ℂ
  let : FiniteDimensional ℂ (R.envelopingCenter ⧸ I) :=
    finiteDimensional_quotient_compactTranslateSmoothAnnihilator hf hR hz
  let T (w : W) : R.envelopingCenter →ₗ[ℂ] S :=
    (LinearMap.applyₗ (R := ℂ) (B w)).comp
      ((D).toLinearMap.comp R.envelopingCenter.val.toLinearMap)
  let L (w : W) := I.liftQ (T w) (fun z hz' => LinearMap.mem_ker.mpr (hz' w))
  let b := Module.finBasis ℂ W
  let V₀ : Submodule ℂ S := ⨆ i, LinearMap.range (L (b i))
  let : ∀ i, FiniteDimensional ℂ (LinearMap.range (L (b i))) := fun _ => inferInstance
  let : FiniteDimensional ℂ V₀ := Submodule.finiteDimensional_iSup _
  let V := compactTranslateCentralSpan hf
  have hle : V ≤ V₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨z, w⟩, rfl⟩
    change D (z : U) (B w) ∈ V₀
    have he : D (z : U) (B w) = ∑ i, b.repr w i • D (z : U) (B (b i)) := by
      have h := congrArg ((D (z : U)).comp B) (b.sum_repr w)
      simpa only [map_sum, map_smul, LinearMap.comp_apply] using h.symm
    rw [he]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem i ⟨I.mkQ z, rfl⟩
  let : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hle
  have hmem (z : R.envelopingCenter) (w : W) : D (z : U) (B w) ∈ V :=
    Submodule.subset_span ⟨(z, w), rfl⟩
  have hspan {V' : Submodule ℂ S} (A : Module.End ℂ S)
      (h : ∀ (z : R.envelopingCenter) (w : W), A (D (z : U) (B w)) ∈ V') :
      ∀ p ∈ V, A p ∈ V' := by
    apply (show V ≤ V'.comap A from Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨z, w⟩, rfl⟩
    exact h z w
  have hc : R.casimir Y s ∈ R.envelopingCenter :=
    RealReductiveGroup.casimir_mem_envelopingCenter hY
      (fun a => (R.dagger_eq_smul_of_adapted hs a).1)
      (fun a => (R.dagger_eq_smul_of_adapted hs a).2)
  let Z : R.envelopingCenter := ⟨R.casimir Y s, hc⟩
  have hC : ∀ p ∈ V, D (Z : U) p ∈ V := by
    refine hspan _ fun z w => ?_
    exact (by simpa only [Subalgebra.coe_mul, map_mul, Module.End.mul_apply] using hmem (Z * z) w)
  have hX (X : R.realKAlgebra) : ∀ p ∈ V, R.smoothScalarRightDerivative (X : R.lieAlgebra) p ∈ V := by
    refine hspan _ fun z w => ?_
    let a : U := ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
    have hcomm := congrArg (fun q : U => D q (B w)) ((Subalgebra.mem_center_iff.mp z.2) a)
    simp only [map_mul, Module.End.mul_apply] at hcomm
    rw [← R.smoothScalarRightEnveloping_real (X : R.lieAlgebra)]
    change D a (D (z : U) (B w)) ∈ V
    rw [hcomm]
    rw [show D a = R.smoothScalarRightDerivative (X : R.lieAlgebra) from
      R.smoothScalarRightEnveloping_real _,
      rightDerivative_compactTranslateSmoothInclusion hf X w]
    exact hmem z _
  refine ⟨V, inferInstance, fun w => ?_, fun p hp => ?_⟩
  · simpa only [OneMemClass.coe_one, map_one, Module.End.one_apply] using hmem 1 w
  · rw [RealReductiveGroup.laplacian_eq_lift_casimir_add R.smoothScalarRightLieAction Y s,
      LinearMap.add_apply, LinearMap.sum_apply]
    refine V.add_mem (hC p hp) (Submodule.sum_mem V fun i _ => ?_)
    rcases hs i with ⟨hi, _⟩ | ⟨_, hi⟩
    · simp [hi]
    · rw [LinearMap.smul_apply, Module.End.mul_apply, R.smoothScalarRightLieAction_real]
      exact V.smul_mem _ (hX ⟨Y i, hi⟩ _ (hX ⟨Y i, hi⟩ p hp))

/-- A compact translate satisfies a polynomial relation in the Laplacian associated
to an adapted orthonormal basis. -/
theorem exists_poly_laplacian_compactTranslate
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0)
    (s : Fin N → ℝ)
    (hs : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra))
    (w : W) :
    ∃ (m : ℕ) (c : ℕ → ℂ), c m ≠ 0 ∧
      ∑ j ∈ Finset.range (m + 1), c j • (R.laplacian R.smoothScalarRightLieAction Y ^ j) (B w) = 0 := by
  obtain ⟨V, hV, hB, hΔ⟩ :=
    exists_finiteDimensional_laplacianStable_compactTranslates hf hR hz hK Y hY s hs
  let : FiniteDimensional ℂ V := hV
  exact exists_poly_of_mem_finiteDimensional _ V hΔ (hB w)

end Langlands.RealReductive
