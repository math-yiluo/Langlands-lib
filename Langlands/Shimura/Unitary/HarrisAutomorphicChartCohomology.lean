import Langlands.Shimura.Unitary.HarrisAutomorphicInvariantComplements
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInjectivity

/-! # Injectivity on relative cohomology by restriction to arithmetic charts -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.QuotientIntegration
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower E F A] [finiteA : Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) (χ : positiveRealScalars →* ℂˣ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "inc" => D.actualUnitaryPairInclusion C
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "Forms" => fixedVectors (R := ℂ) (V := Aχ)
  (D.automorphicCharacterFiniteAction C z χ) U.subgroup
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) U.subgroup
local notation "ρf" => D.automorphicCharacterLevelKAction C z χ
  (D.positiveRealScalarStabilizer_commute C) U.subgroup
local notation "πQ" => D.harrisLevelUnitaryLieAction C U χ
local notation "Δ" => D.normalizedChartLattice C U
local notation "restrictCharts" => D.harrisAutomorphicChartRestriction C χ U

private local instance : Fintype I := Fintype.ofFinite I

private local instance : AddCommGroup Aχ := Submodule.addCommGroup _

private local instance : AddCommGroup Forms := Submodule.addCommGroup _

private local instance (i : D.NormalizedChartIndex U) : AddCommGroup (harrisUnitaryFiniteSmooth (Δ i)) :=
  Submodule.addCommGroup _

/-- The unitary compact group acts on fixed-character, fixed-level forms by restriction
from the actual archimedean centralizer. -/
abbrev harrisLevelUnitaryKAction : Representation ℂ Kc Forms :=
  (ρf).comp (inc).groupHom

local notation "ρQ" => D.harrisLevelUnitaryKAction C U χ

omit finiteA in
private theorem levelUnitary_isFiniteVector (f : Forms) : FiniteVectors.IsFiniteVector ρQ f := by
  let e := (Aχ).subtype ∘ₗ (fixedVectors (R := ℂ) (V := Aχ)
    (D.automorphicCharacterFiniteAction C z χ) U.subgroup).subtype
  let σ := (D.automorphicKAction C).comp (inc).groupHom
  have hf : FiniteVectors.IsFiniteVector σ (e f) := by
    have hfin := D.isFiniteVector_automorphicKAction C f.1.1
    let : Module.Finite ℂ (FiniteVectors.orbitSpan (D.automorphicKAction C) f.1.1) := hfin
    apply Submodule.finiteDimensional_of_le
      (S₂ := FiniteVectors.orbitSpan (D.automorphicKAction C) f.1.1)
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k =>
      FiniteVectors.action_mem_orbitSpan (D.automorphicKAction C) ((inc).groupHom k) f.1.1)
  exact (FiniteVectors.isFiniteVector_map_iff
    (ρ := ρQ) (σ := σ) ⟨e, fun _ => rfl⟩
    (fun _ _ h => Subtype.ext (Subtype.ext h)) f).mp hf

private theorem chartRestriction_lie_real (Y : HarrisUnitaryLieModel n I d)
    (f : Forms) (i : D.NormalizedChartIndex U) :
    restrictCharts (πQ (HarrisUnitaryLieAlgebra.mk (Y : M)) f) i =
      harrisUnitarySmoothDifferential (Δ i) (HarrisUnitaryLieAlgebra.mk (Y : M)) (restrictCharts f i) := by
  let e := D.normOneRealLieChart C
  let X : LinearMap.ker ν := e.symm Y
  have hY : D.normOneRealLieChart C X = Y := e.apply_symm_apply Y
  have hX : (inc).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M)) = (1 : ℂ) ⊗ₜ[ℝ] X.val := by
    change (D.complexLieChartEquiv C).symm
      (harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y : M))) = _
    have h := D.normOneRealLieChart_complexInclusion C X
    rw [hY] at h
    rw [← h, LieEquiv.symm_apply_apply]
  change restrictCharts (πf ((inc).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M))) f) i = _
  rw [hX, harrisUnitarySmoothDifferential_real]
  simpa only [hY] using D.harrisAutomorphicChartRestriction_normOneDirectional C χ U X f i

/-- Normalized chart restriction commutes with the complexified unitary Lie action. -/
theorem harrisAutomorphicChartRestriction_lie (X : 𝔤¹) (f : Forms) (i : D.NormalizedChartIndex U) :
    restrictCharts (πQ X f) i = harrisUnitarySmoothDifferential (Δ i) X (restrictCharts f i) := by
  obtain ⟨Y, Z, rfl⟩ : ∃ Y Z : HarrisUnitaryLieModel n I d,
    X = HarrisUnitaryLieAlgebra.mk (Y : M) + (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
    exists_harrisUnitaryRealDirections X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, D.chartRestriction_lie_real C U χ]

/-- Restriction to the normalized adelic charts intertwines the actions of the unitary
relative pair. -/
def harrisAutomorphicChartRestrictionIntertwiner :
    coefficientIntertwiners ρQ πQ (harrisUnitaryFamilyCompactAction Δ)
      (harrisUnitaryFamilyDifferential Δ) :=
  ⟨restrictCharts, mem_coefficientIntertwiners.mpr
    ⟨fun k f => funext fun i => D.harrisAutomorphicChartRestriction_compact C χ U k f i,
      fun X f => funext fun i => D.harrisAutomorphicChartRestriction_lie C U χ X f i⟩⟩

private theorem chartRestriction_mem_finite (f : Forms) (i : D.NormalizedChartIndex U) :
    restrictCharts f i ∈ harrisUnitaryFiniteSmooth (Δ i) := by
  let e : (ρQ).IntertwiningMap (harrisUnitarySmoothCompactAction n I d (Δ i)) :=
    { toLinearMap := (LinearMap.proj i).comp restrictCharts
      isIntertwining' := fun k => LinearMap.ext fun f =>
        D.harrisAutomorphicChartRestriction_compact C χ U k f i }
  exact (D.levelUnitary_isFiniteVector C U χ f).map e

private def chartFiniteRestriction (hn : 0 < n) :
    coefficientIntertwiners ρQ πQ (harrisUnitaryFiniteFamilyCompactAction Δ)
      (harrisUnitaryFiniteFamilyDifferential Δ hn) :=
  ⟨LinearMap.pi fun i => ((LinearMap.proj i).comp restrictCharts).codRestrict
      (harrisUnitaryFiniteSmooth (Δ i)) fun f => D.chartRestriction_mem_finite C U χ f i,
    mem_coefficientIntertwiners.mpr
      ⟨fun k f => funext fun i => Subtype.ext
          (D.harrisAutomorphicChartRestriction_compact C χ U k f i),
        fun X f => funext fun i => Subtype.ext
          (D.harrisAutomorphicChartRestriction_lie C U χ X f i)⟩⟩

private theorem chartFiniteRestriction_injective (hn : 0 < n) :
    Function.Injective (D.chartFiniteRestriction C U χ hn).1 := by
  intro f g h
  apply D.harrisAutomorphicChartRestriction_injective C χ U
  funext i
  exact congrArg Subtype.val (congrFun h i)

omit finiteA in
private theorem levelUnitary_covariant (k : Kc) (X : 𝔤¹) (f : Forms) :
    ρQ k (πQ X f) = πQ ((Q).ad k X) (ρQ k f) := by
  change ρf ((inc).groupHom k) (πf ((inc).lieHom X) f) =
    πf ((inc).lieHom ((Q).ad k X)) (ρf ((inc).groupHom k) f)
  rw [(inc).map_ad]
  apply Subtype.ext
  apply Subtype.ext
  exact D.automorphicKAction_automorphicLie_apply C _ _ f.1.1

/-- For a division algebra and a split intertwining inclusion of finite-dimensional
coefficients, the chart restriction induces an injection on relative unitary cohomology. -/
abbrev HarrisAutomorphicChartCohomologyInjectivityStatement : Prop :=
  D.IsDivision →
    ∀ {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
      [Module.Finite ℂ W₁] [Module.Finite ℂ W₂]
      {σ₁ : Representation ℂ Kc W₁} {τ₁ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W₁}
      {σ₂ : Representation ℂ Kc W₂} {τ₂ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W₂}
      (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) (s : coefficientIntertwiners σ₂ τ₂ σ₁ τ₁),
      (∀ w, s.1 (g.1 w) = w) → ∀ q : ℕ, Function.Injective ((Q).cohomologyMap
        (tensorMapCoefficientIntertwiners (D.harrisAutomorphicChartRestrictionIntertwiner C U χ) g)
        q)

/-- The compact arithmetic quotients and their Haar pairings give chart injectivity
in every degree. -/
theorem harrisAutomorphicChartRestriction_cohomologyMap_injective :
    D.HarrisAutomorphicChartCohomologyInjectivityStatement C U χ := by
  intro hD W₁ W₂ _ _ _ _ _ _ σ₁ τ₁ σ₂ τ₂ g s hs q
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let : Fact D.IsDivision := ⟨hD⟩
  let : Finite (D.NormalizedChartIndex U) := D.finite_normalizedChartIndex C hD U
  let : Fintype (D.NormalizedChartIndex U) := Fintype.ofFinite _
  let (i : D.NormalizedChartIndex U) : CompactSpace (LeftQuotient (Δ i)) :=
    D.compactSpace_chartUnitaryLattice C hD U i.out.1 i.out.2
  have hΔ (i : D.NormalizedChartIndex U) : IsDiscrete (Δ i : Set (HarrisUnitaryGroup n I d)) :=
    isDiscrete_iff_discreteTopology.mpr (D.discreteTopology_chartUnitaryLattice C U _ i.out.2)
  obtain ⟨J, _, Y, T, hZc, hΩ, hTfin, hTann⟩ := D.exists_harrisLevelForms_centralCasimir C U χ
  exact cohomologyMap_injective_of_central_finiteKernels (Q)
    (D.harrisAutomorphicChartRestrictionIntertwiner C U χ)
    (D.chartFiniteRestriction C U χ hn)
    (D.chartFiniteRestriction_injective C U χ hn)
    (harrisUnitaryFiniteFamilyInclusion Δ hn)
    (harrisUnitaryFiniteFamilyInclusion_injective Δ hn)
    (mem_range_harrisUnitaryFiniteFamilyInclusion Δ hn) (fun _ => rfl)
    (D.levelUnitary_covariant C U χ) (D.levelUnitary_isFiniteVector C U χ)
    (harrisUnitaryFiniteFamilyPairing Δ hΔ) (harrisUnitaryFiniteFamilyPairing_definite Δ hΔ)
    (harrisUnitaryFiniteFamilyPairing_compact Δ hΔ)
    (harrisUnitaryFiniteFamilyPairing_lie Δ hΔ hn) (fun j => HarrisUnitaryLieAlgebra.mk (Y j : M))
    (fun x y => harrisUnitaryFiniteFamilyCasimir_selfAdjoint Δ hΔ hn Y x y)
    (fun v => harrisUnitaryFiniteFamilyCasimir_locallyFinite Δ hn Y hZc v)
    T 2 hΩ hTfin hTann g s hs q

end Langlands.Shimura.CentralSimpleUnitaryData
