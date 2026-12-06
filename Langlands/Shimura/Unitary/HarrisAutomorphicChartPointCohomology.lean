import Langlands.Shimura.Unitary.HarrisAutomorphicChartCohomology
import Langlands.Shimura.Unitary.HarrisAutomorphicChartPointRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMSliceRestriction

/-! # Relative cohomology of chart restrictions at arbitrary normalized points -/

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
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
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

private local instance : Fintype I := Fintype.ofFinite I

private local instance : AddCommGroup Aχ := Submodule.addCommGroup _

private local instance : AddCommGroup Forms := Submodule.addCommGroup _

private local instance (L : Subgroup (HarrisUnitaryGroup n I d)) :
    AddCommGroup (harrisUnitaryFiniteSmooth L) :=
  Submodule.addCommGroup _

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
    (f : Forms) (p : G₁ × Gf) :
    D.harrisAutomorphicChartRestrictionAt C χ U p (πQ (HarrisUnitaryLieAlgebra.mk (Y : M)) f) =
      harrisUnitarySmoothDifferential (D.normalizedChartLatticeAt C U p)
        (HarrisUnitaryLieAlgebra.mk (Y : M)) (D.harrisAutomorphicChartRestrictionAt C χ U p f) := by
  let e := D.normOneRealLieChart C
  let X : LinearMap.ker ν := e.symm Y
  have hY : D.normOneRealLieChart C X = Y := e.apply_symm_apply Y
  have hX : (inc).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M)) = (1 : ℂ) ⊗ₜ[ℝ] X.val := by
    change (D.complexLieChartEquiv C).symm
      (harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y : M))) = _
    have h := D.normOneRealLieChart_complexInclusion C X
    rw [hY] at h
    rw [← h, LieEquiv.symm_apply_apply]
  change D.harrisAutomorphicChartRestrictionAt C χ U p
    (πf ((inc).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M))) f) = _
  rw [hX, harrisUnitarySmoothDifferential_real]
  simpa only [hY] using D.harrisAutomorphicChartRestrictionAt_normOneDirectional C χ U X f p

/-- At any normalized adelic point chart restriction intertwines the complexified
unitary Lie action. -/
theorem harrisAutomorphicChartRestrictionAt_lie (X : 𝔤¹) (f : Forms) (p : G₁ × Gf) :
    D.harrisAutomorphicChartRestrictionAt C χ U p (πQ X f) =
      harrisUnitarySmoothDifferential (D.normalizedChartLatticeAt C U p) X
        (D.harrisAutomorphicChartRestrictionAt C χ U p f) := by
  obtain ⟨Y, Z, rfl⟩ : ∃ Y Z : HarrisUnitaryLieModel n I d,
    X = HarrisUnitaryLieAlgebra.mk (Y : M) + (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
    exists_harrisUnitaryRealDirections X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    D.chartRestriction_lie_real C U χ]

/-- Restriction at one chart point intertwines the unitary relative pair. -/
def harrisAutomorphicChartRestrictionAtIntertwiner (p : G₁ × Gf) :
    coefficientIntertwiners ρQ πQ
      (harrisUnitarySmoothCompactAction n I d (D.normalizedChartLatticeAt C U p))
      (harrisUnitarySmoothLieAction (D.normalizedChartLatticeAt C U p)) :=
  ⟨D.harrisAutomorphicChartRestrictionAt C χ U p, mem_coefficientIntertwiners.mpr
    ⟨fun k f => D.harrisAutomorphicChartRestrictionAt_compact C χ U k f p,
      fun X f => by
        rw [← harrisUnitarySmoothDifferential_eq_lieAction]
        exact D.harrisAutomorphicChartRestrictionAt_lie C U χ X f p⟩⟩

local notation "Δb(" b ")" =>
  (fun i : D.NormalizedChartIndex U => D.normalizedChartLatticeAt C U (b i))

/-- Restriction to a family of normalized adelic points intertwines the unitary relative pair. -/
def harrisAutomorphicChartFamilyRestrictionIntertwiner (b : D.NormalizedChartIndex U → G₁ × Gf) :
    coefficientIntertwiners ρQ πQ (harrisUnitaryFamilyCompactAction (Δb(b)))
      (harrisUnitaryFamilyDifferential (Δb(b))) :=
  ⟨D.harrisAutomorphicChartFamilyRestriction C χ U b, mem_coefficientIntertwiners.mpr
    ⟨fun k f => funext fun i => D.harrisAutomorphicChartRestrictionAt_compact C χ U k f (b i),
      fun X f => funext fun i => D.harrisAutomorphicChartRestrictionAt_lie C U χ X f (b i)⟩⟩

/-- The chart restriction intertwiner at the chosen double-coset representatives is the
family intertwiner at those representatives. -/
theorem harrisAutomorphicChartRestrictionIntertwiner_eq_family :
    D.harrisAutomorphicChartRestrictionIntertwiner C U χ =
      D.harrisAutomorphicChartFamilyRestrictionIntertwiner C U χ fun i => i.out :=
  Subtype.ext (D.harrisAutomorphicChartRestriction_eq_familyRestriction C χ U)

private theorem chartRestriction_mem_finite (b : D.NormalizedChartIndex U → G₁ × Gf)
    (f : Forms) (i : D.NormalizedChartIndex U) :
    D.harrisAutomorphicChartRestrictionAt C χ U (b i) f ∈
      harrisUnitaryFiniteSmooth (D.normalizedChartLatticeAt C U (b i)) := by
  let e : (ρQ).IntertwiningMap (harrisUnitarySmoothCompactAction n I d (Δb(b) i)) :=
    { toLinearMap := D.harrisAutomorphicChartRestrictionAt C χ U (b i)
      isIntertwining' := fun k => LinearMap.ext fun f =>
        D.harrisAutomorphicChartRestrictionAt_compact C χ U k f (b i) }
  exact (D.levelUnitary_isFiniteVector C U χ f).map e

private def chartFiniteRestriction (b : D.NormalizedChartIndex U → G₁ × Gf) (hn : 0 < n) :
    coefficientIntertwiners ρQ πQ (harrisUnitaryFiniteFamilyCompactAction (Δb(b)))
      (harrisUnitaryFiniteFamilyDifferential (Δb(b)) hn) :=
  ⟨LinearMap.pi fun i => (D.harrisAutomorphicChartRestrictionAt C χ U (b i)).codRestrict
      (harrisUnitaryFiniteSmooth (Δb(b) i)) fun f => D.chartRestriction_mem_finite C U χ b f i,
    mem_coefficientIntertwiners.mpr
      ⟨fun k f => funext fun i => Subtype.ext
          (D.harrisAutomorphicChartRestrictionAt_compact C χ U k f (b i)),
        fun X f => funext fun i => Subtype.ext
          (D.harrisAutomorphicChartRestrictionAt_lie C U χ X f (b i))⟩⟩

private theorem chartFiniteRestriction_injective (b : D.NormalizedChartIndex U → G₁ × Gf) (hn : 0 < n)
    (hb : ∀ i, DoubleCoset.mk D.normalizedRationalDiagonal.range
      (D.normalizedLevelOpen U).toSubgroup (b i) = i) :
    Function.Injective (D.chartFiniteRestriction C U χ b hn).1 := by
  intro f g h
  apply D.harrisAutomorphicChartFamilyRestriction_injective C χ U b hb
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

/-- For a division algebra and a split inclusion of finite-dimensional coefficients,
restriction at double-coset representatives is injective on relative unitary cohomology. -/
abbrev HarrisAutomorphicChartFamilyCohomologyInjectivityStatement
    (b : D.NormalizedChartIndex U → G₁ × Gf) : Prop :=
  (∀ i, DoubleCoset.mk D.normalizedRationalDiagonal.range
    (D.normalizedLevelOpen U).toSubgroup (b i) = i) →
  D.IsDivision →
    ∀ {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
      [Module.Finite ℂ W₁] [Module.Finite ℂ W₂]
      {σ₁ : Representation ℂ Kc W₁} {τ₁ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W₁}
      {σ₂ : Representation ℂ Kc W₂} {τ₂ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W₂}
      (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) (s : coefficientIntertwiners σ₂ τ₂ σ₁ τ₁),
      (∀ w, s.1 (g.1 w) = w) → ∀ q : ℕ, Function.Injective ((Q).cohomologyMap
        (tensorMapCoefficientIntertwiners (D.harrisAutomorphicChartFamilyRestrictionIntertwiner C U χ b) g)
        q)

/-- The compact arithmetic quotients and their Haar pairings give chart injectivity
in every degree. -/
theorem harrisAutomorphicChartFamilyRestriction_cohomologyMap_injective
    (b : D.NormalizedChartIndex U → G₁ × Gf) :
    D.HarrisAutomorphicChartFamilyCohomologyInjectivityStatement C U χ b := by
  intro hb hD W₁ W₂ _ _ _ _ _ _ σ₁ τ₁ σ₂ τ₂ g s hs q
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let : Fact D.IsDivision := ⟨hD⟩
  let : Finite (D.NormalizedChartIndex U) := D.finite_normalizedChartIndex C hD U
  let : Fintype (D.NormalizedChartIndex U) := Fintype.ofFinite _
  let (i : D.NormalizedChartIndex U) : CompactSpace (LeftQuotient (Δb(b) i)) :=
    D.compactSpace_chartUnitaryLattice C hD U (b i).1 (b i).2
  have hΔ (i : D.NormalizedChartIndex U) : IsDiscrete (Δb(b) i : Set (HarrisUnitaryGroup n I d)) :=
    isDiscrete_iff_discreteTopology.mpr (D.discreteTopology_chartUnitaryLattice C U _ (b i).2)
  obtain ⟨J, _, Y, T, hZc, hΩ, hTfin, hTann⟩ := D.exists_harrisLevelForms_centralCasimir C U χ
  exact cohomologyMap_injective_of_central_finiteKernels (Q)
    (D.harrisAutomorphicChartFamilyRestrictionIntertwiner C U χ b)
    (D.chartFiniteRestriction C U χ b hn)
    (D.chartFiniteRestriction_injective C U χ b hn hb)
    (harrisUnitaryFiniteFamilyInclusion (Δb(b)) hn)
    (harrisUnitaryFiniteFamilyInclusion_injective (Δb(b)) hn)
    (mem_range_harrisUnitaryFiniteFamilyInclusion (Δb(b)) hn) (fun _ => rfl)
    (D.levelUnitary_covariant C U χ) (D.levelUnitary_isFiniteVector C U χ)
    (harrisUnitaryFiniteFamilyPairing (Δb(b)) hΔ) (harrisUnitaryFiniteFamilyPairing_definite (Δb(b)) hΔ)
    (harrisUnitaryFiniteFamilyPairing_compact (Δb(b)) hΔ)
    (harrisUnitaryFiniteFamilyPairing_lie (Δb(b)) hΔ hn) (fun j => HarrisUnitaryLieAlgebra.mk (Y j : M))
    (fun x y => harrisUnitaryFiniteFamilyCasimir_selfAdjoint (Δb(b)) hΔ hn Y x y)
    (fun v => harrisUnitaryFiniteFamilyCasimir_locallyFinite (Δb(b)) hn Y hZc v)
    T 2 hΩ hTfin hTann g s hs q

end Langlands.Shimura.CentralSimpleUnitaryData
