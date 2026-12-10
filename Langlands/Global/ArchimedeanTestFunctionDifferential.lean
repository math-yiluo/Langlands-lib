import Langlands.Analysis.Meromorphic.CompactTestJets
import Langlands.Global.ArchimedeanEnvelopingAction

/-! # Enveloping derivatives of compactly supported matrix tests -/

noncomputable section

open Set TopologicalSpace
open scoped Classical ContDiff Distributions Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Analysis

/-- Continuity of all finite jets gives continuity in the compact test function topology. -/
theorem continuousOn_testFunction_of_compactJets {W X : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]
    (L : Compacts W) {S : Set X} (F : X → 𝓓_{L}(W, ℂ))
    (hF : ∀ m : ℕ, ∃ J : X → compactTestJetSpace (F := ℂ) L m,
      ContinuousOn J S ∧ ∀ x ∈ S, ∀ w, compactTestJetEval L m w (J x) = F x w) :
    ContinuousOn F S := by
  rw [continuousOn_iff_continuous_domRestrict, ContDiffMapSupportedIn.continuous_iff_comp]
  intro m
  obtain ⟨J, hJ, hval⟩ := hF m
  let i : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let Jm (x : S) := (J x.val).val i
  have hJm : Continuous Jm :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (continuousOn_iff_continuous_domRestrict.mp hJ))
  apply hJm.congr
  intro x
  let f : 𝓓^{(m : ℕ∞)}_{L}(W, ℂ) :=
    ContDiffMapSupportedIn.monoLM ℂ (F x.val)
  have hf : (f : W → ℂ) = F x.val := by simp [f]
  have hjet : J x.val = compactTestJet L m f := by
    apply compactTestJetEval_separates
    intro w
    rw [compactTestJetEval_apply, hval x.val x.property, hf]
  change (J x.val).val i = ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ m (F x.val)
  rw [hjet]
  apply BoundedContinuousFunction.ext
  intro w
  change (compactTestJetCoordinates L m f i) w =
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ m (F x.val) w
  rw [compactTestJetCoordinates_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply, hf]

end Langlands.Analysis

namespace Langlands.Global.ArchimedeanGL

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

local notation "M" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "coords" => archimedeanGLCoordinates K r

/-- Restriction of a smooth matrix test to the genuine archimedean group. -/
def testFunctionSmoothRestriction {L : Compacts M} (f : 𝓓_{L}(M, ℂ)) :
    SmoothFunctions K r :=
  ⟨fun g => f ((coords g : G∞) : M), by
    change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun x : G∞ => f (coords ((coords).symm x) : M))
    simpa only [ContinuousMulEquiv.apply_symm_apply, Function.comp_def] using!
      f.contDiff.contMDiff.comp (Units.contMDiff_val (𝕜 := ℝ) (n := ∞))⟩

@[simp]
theorem testFunctionSmoothRestriction_apply {L : Compacts M} (f : 𝓓_{L}(M, ℂ))
    (g : Matrix.GeneralLinearGroup (Fin r) (NumberField.InfiniteAdeleRing K)) :
    (testFunctionSmoothRestriction f).val g = f (coords g : M) := rfl

/-- The left-invariant matrix derivative on tests supported in a fixed compact set. -/
def testFunctionRealDifferential (L : Compacts M) (Y : RealLieAlgebra K r) :
    𝓓_{L}(M, ℂ) →L[ℝ] 𝓓_{L}(M, ℂ) :=
  (ContDiffMapSupportedIn.bilinLeftCLM
    (ContinuousLinearMap.apply ℝ ℂ (E' := M)).flip
    (contDiff_id.mul (contDiff_const (c := realLieAlgebraToMatrix K r Y)))).comp
      (ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤)

private theorem testFunctionRealDifferential_apply (L : Compacts M) (Y : RealLieAlgebra K r)
    (f : 𝓓_{L}(M, ℂ)) (x : M) :
    testFunctionRealDifferential L Y f x = fderiv ℝ f x (x * realLieAlgebraToMatrix K r Y) := by
  simp only [testFunctionRealDifferential, ContinuousLinearMap.comp_apply,
    ContDiffMapSupportedIn.bilinLeftCLM_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply, id_eq]
  rw [ContDiffMapSupportedIn.fderivCLM_apply_of_le ℝ f (by simp)]

/-- Each archimedean enveloping derivative has a continuous operator on the space of
matrix tests with fixed compact support. Its restriction is the genuine group action. -/
theorem exists_testFunctionEnvelopingOperator (L : Compacts M) (a : EnvelopingAlgebra K r) :
    ∃ T : 𝓓_{L}(M, ℂ) →L[ℝ] 𝓓_{L}(M, ℂ), ∀ f,
      testFunctionSmoothRestriction (T f) = envelopingAction K r a (testFunctionSmoothRestriction f) := by
  have hLie (Y : ComplexLieAlgebra K r) :
      ∃ T : 𝓓_{L}(M, ℂ) →L[ℝ] 𝓓_{L}(M, ℂ), ∀ f,
        testFunctionSmoothRestriction (T f) = complexSmoothLieAction K r Y
          (testFunctionSmoothRestriction f) := by
    induction Y using TensorProduct.inductionOn with
    | tmul z Y =>
        refine ⟨z • testFunctionRealDifferential L Y, fun f => Subtype.ext (funext fun g => ?_)⟩
        rw [complexSmoothLieAction_tmul, LinearMap.smul_apply, testFunctionSmoothRestriction_apply]
        change z • testFunctionRealDifferential L Y f (coords g : M) =
          z • (smoothDifferential K r Y (testFunctionSmoothRestriction f)).val g
        rw [testFunctionRealDifferential_apply,
          smoothDifferential_eq_of_extension K r Y _ f (fun h => by simp)]
    | add Y Z hY hZ =>
        obtain ⟨T, hT⟩ := hY
        obtain ⟨U, hU⟩ := hZ
        refine ⟨T + U, fun f => ?_⟩
        rw [map_add, LinearMap.add_apply, ← hT f, ← hU f]
        rfl
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ (ComplexLieAlgebra K r)) a
  change ∃ T : 𝓓_{L}(M, ℂ) →L[ℝ] 𝓓_{L}(M, ℂ), ∀ f,
    testFunctionSmoothRestriction (T f) = envelopingAction K r
      (UniversalEnvelopingAlgebra.mkAlgHom ℂ _ t) (testFunctionSmoothRestriction f)
  induction t using TensorAlgebra.induction with
  | algebraMap z =>
      refine ⟨z • ContinuousLinearMap.id ℝ _, fun f => ?_⟩
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply]
      rfl
  | ι Y =>
      change ∃ T : 𝓓_{L}(M, ℂ) →L[ℝ] 𝓓_{L}(M, ℂ), ∀ f,
        testFunctionSmoothRestriction (T f) = envelopingAction K r
          (envelopingGenerator K r Y) (testFunctionSmoothRestriction f)
      simp only [envelopingAction_generator]
      exact hLie Y
  | mul t u ht hu =>
      obtain ⟨T, hT⟩ := ht
      obtain ⟨U, hU⟩ := hu
      refine ⟨T.comp U, fun f => ?_⟩
      rw [ContinuousLinearMap.comp_apply, hT, hU, map_mul, envelopingAction_mul]
  | add t u ht hu =>
      obtain ⟨T, hT⟩ := ht
      obtain ⟨U, hU⟩ := hu
      refine ⟨T + U, fun f => ?_⟩
      rw [map_add, map_add, LinearMap.add_apply, ← hT f, ← hU f]
      rfl

end Langlands.Global.ArchimedeanGL
