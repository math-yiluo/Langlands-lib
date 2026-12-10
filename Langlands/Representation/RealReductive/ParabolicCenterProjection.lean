import Langlands.Algebra.HarishChandra.BorelIndependence
import Langlands.Algebra.HarishChandra.RealWeightCenterProjection
import Langlands.Representation.RealReductive.ComplexNilradical
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.ParabolicLeviAlgebra
import Langlands.Representation.RealReductive.ParabolicNilradical

/-! # The center projection for the regular element of a real parabolic -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Algebra Langlands.Algebra.HarishChandra LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "g" => R.lieAlgebra
local notation "gC" => R.complexLieAlgebra
local notation "X₀" => ((1 : ℂ) ⊗ₜ[ℝ] P.regularLie : gC)
local notation "ad₀" => ad ℝ g P.regularLie
local notation "adC" => ad ℂ gC X₀

private theorem regularComplexAdjoint_eq :
    adC = (ad₀).baseChange ℂ :=
  LinearMap.ext (ad_one_tmul_apply P.regularLie)

private theorem iSup_real_eigenspaces_regularComplexAdjoint :
    (⨆ μ : ℝ, (adC).eigenspace (μ : ℂ)) = ⊤ := by
  have hr := R.iSup_eigenspace_ad_eq_top (H := P.regularLie)
    (R.mem_pSpace.mpr P.dagger_regular)
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    have hy : y ∈ ⨆ μ : ℝ, (ad₀).eigenspace μ := hr ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun z => c ⊗ₜ[ℝ] z ∈ _) _ hy ?_ ?_ ?_
    · intro μ z hz
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.mpr ?_)
      rw [P.regularComplexAdjoint_eq]
      exact BaseChangeEigenvectors.baseChange_tmul_eigen ad₀ μ c
        (Module.End.mem_eigenspace_iff.mp hz)
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro z w hz hw
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hz hw
  | add y z hy hz => exact Submodule.add_mem _ hy hz

/-- Every eigenvalue of the complexified regular adjoint action is real. -/
theorem regularComplexAdjoint_eigenvalue_isReal {x : gC} (hx : x ≠ 0) {μ : ℂ}
    (hμ : ⁅X₀, x⁆ = μ • x) : μ = (μ.re : ℂ) := by
  have hmem : μ ∈ Set.range ((↑) : ℝ → ℂ) := by
    by_contra hn
    have hd := (adC).eigenspaces_iSupIndep.disjoint_biSup hn
    rw [iSup_range, P.iSup_real_eigenspaces_regularComplexAdjoint, disjoint_top] at hd
    have hz : x ∈ (adC).eigenspace μ := Module.End.mem_eigenspace_iff.mpr hμ
    rw [hd, Submodule.mem_bot] at hz
    exact hx hz
  obtain ⟨t, rfl⟩ := hmem
  rw [Complex.ofReal_re]

/-- In the real Lie algebra the nilradical is the sum of the positive eigenspaces of the
regular adjoint action. -/
theorem nilradical_eq_map_iwasawaNilpotentSpace :
    P.nilradical = (R.iwasawaNilpotentSpace P.regularLie).map (g).toSubmodule.subtype := by
  refine le_antisymm ?_ P.iwasawaNilpotentSpace_le_nilradical
  rw [nilradical]
  refine iSup_le fun α => iSup_le fun hα x hx => ?_
  obtain ⟨hl, h⟩ := P.mem_rootSpace.mp hx
  refine ⟨⟨x, hl⟩, ?_, rfl⟩
  change (⟨x, hl⟩ : g) ∈ ⨆ μ : {t : ℝ // 0 < t}, (ad₀).eigenspace μ.val
  refine Submodule.mem_iSup_of_mem ⟨α P.regularElement, hα.2⟩
    (Module.End.mem_eigenspace_iff.mpr (Subtype.ext ?_))
  exact h P.regularElement

/-- The complex nilradical is spanned by the positive weight vectors of any eigenbasis at the
regular element. -/
theorem complexNilradical_eq_span_positive {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ gC) (d : I → ℝ)
    (hd : ∀ i, ⁅X₀, b i⁆ = (d i : ℂ) • b i) :
    P.complexNilradical.toSubmodule = Submodule.span ℂ (b '' {i | 0 < d i}) := by
  classical
  let N := P.nilradical.comap (g).incl.toLinearMap
  have hN : N = R.iwasawaNilpotentSpace P.regularLie := by
    change P.nilradical.comap (g).toSubmodule.subtype = _
    rw [P.nilradical_eq_map_iwasawaNilpotentSpace,
      Submodule.comap_map_eq_of_injective (g).toSubmodule.injective_subtype]
  change N.baseChange ℂ = _
  refine le_antisymm ?_ ?_
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [hN] at hx
    change x ∈ ⨆ μ : {t : ℝ // 0 < t}, (ad₀).eigenspace μ.val at hx
    change (1 : ℂ) ⊗ₜ[ℝ] x ∈ _
    refine Submodule.iSup_induction (motive := fun y => (1 : ℂ) ⊗ₜ[ℝ] y ∈ _) _ hx ?_ ?_ ?_
    · intro μ y hy
      have h := BaseChangeEigenvectors.baseChange_tmul_eigen (K := ℂ) ad₀ μ.val 1
        (Module.End.mem_eigenspace_iff.mp hy)
      rw [← P.regularComplexAdjoint_eq] at h
      have hm := LieWeightProjection.mem_eigenSpan_of_ad b (fun i => (d i : ℂ)) X₀ hd
        (μ.val : ℂ) h
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨i, hi, rfl⟩
      have heq : d i = μ.val := by simpa using congrArg Complex.re hi
      exact ⟨i, show 0 < d i from heq.symm ▸ μ.property, rfl⟩
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have h : (ad₀).baseChange ℂ (b i) = algebraMap ℝ ℂ (d i) • b i := by
      rw [← P.regularComplexAdjoint_eq]
      exact hd i
    have hm := BaseChangeEigenvectors.mem_range_of_baseChange_eigen ad₀ (d i) h
    change b i ∈ (LinearMap.ker (ad₀ - d i • (1 : Module.End ℝ g))).baseChange ℂ at hm
    rw [← Module.End.eigenspace_def] at hm
    have hle : (ad₀).eigenspace (d i) ≤ N := fun x hx =>
      P.mem_nilradical_of_mem_eigenspace hi hx
    exact Submodule.baseChange_mono ℂ hle hm

/-- The relative center projection at the parabolic regular element. -/
theorem exists_centerProjection {H : LieSubalgebra ℂ gC} (B : WeightBasis H)
    (X : H) (hX : (X : gC) = X₀) :
    ∃ p : R.envelopingCenter →ₐ[ℂ]
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)),
      ∀ z : R.envelopingCenter,
        z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
          generatorRightIdeal P.complexNilradical.toSubmodule := by
  have hB (i : Fin B.n) : ⁅X₀, B.b i⁆ = B.w i X • B.b i := by
    rw [← hX]
    exact (mem_weightSpace _ _).mp (B.mem i) X
  have hd (i : Fin B.n) : ⁅X₀, B.b i⁆ = ((B.w i X).re : ℂ) • B.b i := by
    rw [hB, ← P.regularComplexAdjoint_eigenvalue_isReal (B.b.ne_zero i) (hB i)]
  rw [P.complexNilradical_eq_span_positive B.b _ hd]
  exact exists_centerProjection_of_real_weights B.b _ X₀ hd P.complexLeviInclusion
    P.complexLeviInclusion_injective P.complexLeviInclusion_range

end Langlands.RealReductive.ParabolicPair
