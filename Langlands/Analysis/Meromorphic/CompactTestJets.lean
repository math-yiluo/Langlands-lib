import Langlands.Analysis.CompactTestCompleteness

/-! # Banach spaces of finite jets of compactly supported tests -/

noncomputable section

open Filter Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

/-- The ambient space of bounded continuous derivative coordinates through order `n`. -/
abbrev CompactTestJetCoordinates (W F : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :=
  ∀ i : Fin (n + 1), W →ᵇ (W [×i.val]→L[ℝ] F)

/-- Collect the bounded continuous derivatives of a test function through order `n`. -/
def compactTestJetCoordinates (K : Compacts W) (n : ℕ) :
    𝓓^{(n : ℕ∞)}_{K}(W, F) →L[ℂ] CompactTestJetCoordinates W F n :=
  ContinuousLinearMap.pi fun i => ContDiffMapSupportedIn.structureMapCLM ℂ (n : ℕ∞) i.val

/-- The compatible derivative coordinates of all `C^n` functions supported in `K`. -/
def compactTestJetSpace (K : Compacts W) (n : ℕ) :
    Submodule ℂ (CompactTestJetCoordinates W F n) :=
  (compactTestJetCoordinates (F := F) K n).toLinearMap.range

@[simp]
theorem compactTestJetCoordinates_apply (K : Compacts W) (n : ℕ) (i : Fin (n + 1))
    (f : 𝓓^{(n : ℕ∞)}_{K}(W, F)) :
    (compactTestJetCoordinates K n f i : W → W [×i.val]→L[ℝ] F) =
      iteratedFDeriv ℝ i.val f := by
  have hi : (i.val : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  exact (ContDiffMapSupportedIn.structureMapCLM_apply ℂ f).trans (ite_eq_left hi)

/-- The compatibility relations between successive derivative coordinates are
preserved by uniform limits through any fixed finite order. -/
theorem isClosed_compactTestJetSpace (K : Compacts W) (n : ℕ) :
    IsClosed (compactTestJetSpace (F := F) K n : Set (CompactTestJetCoordinates W F n)) := by
  change IsClosed (range (compactTestJetCoordinates (F := F) K n))
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  choose f hf using hu
  have hUniform (i : Fin (n + 1)) :
      TendstoUniformly (fun m => iteratedFDeriv ℝ i.val (f m)) (y i) atTop := by
    have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_apply i).continuousAt.tendsto.comp hy)
    have he (m : ℕ) : (u m i : W → W [×i.val]→L[ℝ] F) = iteratedFDeriv ℝ i.val (f m) := by
      rw [← hf m, compactTestJetCoordinates_apply]
    simpa only [Function.comp_def, he] using h
  have hD (i : ℕ) (hi : i < n) (x : W) :
      HasFDerivAt (y ⟨i, by omega⟩ : W → W [×i]→L[ℝ] F)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => W) F
          (y ⟨i + 1, by omega⟩ x)) x := by
    let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => W) F
    have hu' := c.isometry.uniformContinuous.comp_tendstoUniformly (hUniform ⟨i + 1, by omega⟩)
    apply hasFDerivAt_of_tendstoUniformly hu' ?_ (fun z => (hUniform ⟨i, by omega⟩).tendsto_at z) x
    intro m z
    have hd := (f m).contDiff.differentiable_iteratedFDeriv (m := i) (by exact_mod_cast hi)
    change HasFDerivAt (iteratedFDeriv ℝ i (f m)) (fderiv ℝ (iteratedFDeriv ℝ i (f m)) z) z
    exact (hd z).hasFDerivAt
  let c₀ := continuousMultilinearCurryFin0 ℝ W F
  let g : W → F := fun x => c₀ (y 0 x)
  have he (i : ℕ) (hi : i ≤ n) :
      iteratedFDeriv ℝ i g = (y ⟨i, by omega⟩ : W → W [×i]→L[ℝ] F) := by
    induction i with
    | zero =>
        rw [iteratedFDeriv_zero_eq_comp]
        funext x
        exact c₀.symm_apply_apply (y 0 x)
    | succ i ih =>
        rw [iteratedFDeriv_succ_eq_comp_left, ih (by omega)]
        funext x
        rw [Function.comp_apply, (hD i (by omega) x).fderiv]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => W) F).symm_apply_apply _
  have hSmooth : ContDiff ℝ (n : ℕ) g := by
    refine contDiff_nat_iff_continuous_differentiable.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [he i hi]
      exact (y ⟨i, by omega⟩).continuous
    · rw [he i hi.le]
      exact fun x => (hD i hi x).differentiableAt
  have hSupport : EqOn g 0 (K : Set W)ᶜ := by
    intro x hx
    have ht := (c₀.continuous.tendsto (y 0 x)).comp ((hUniform 0).tendsto_at x)
    change Tendsto (fun m => c₀ (iteratedFDeriv ℝ 0 (f m) x)) atTop (𝓝 (g x)) at ht
    have hz (m : ℕ) : c₀ (iteratedFDeriv ℝ 0 (f m) x) = 0 := by
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, c₀.apply_symm_apply]
      exact (f m).zero_on_compl hx
    have hg : Tendsto (fun _ : ℕ => (0 : F)) atTop (𝓝 (g x)) := by
      simpa only [hz] using ht
    exact tendsto_nhds_unique hg tendsto_const_nhds
  let φ : 𝓓^{(n : ℕ∞)}_{K}(W, F) := ⟨g, hSmooth, hSupport⟩
  refine ⟨φ, funext fun i => BoundedContinuousFunction.ext fun x => ?_⟩
  change (compactTestJetCoordinates K n φ i : W → W [×i.val]→L[ℝ] F) x = y i x
  rw [compactTestJetCoordinates_apply, show (φ : W → F) = g from rfl, he i.val (by omega)]

instance (K : Compacts W) (n : ℕ) [CompleteSpace F] :
    CompleteSpace (compactTestJetSpace (F := F) K n) :=
  (isClosed_compactTestJetSpace K n).isComplete.completeSpace_coe

/-- View a compactly supported test as an element of the space with the finite jet norm. -/
def compactTestJet (K : Compacts W) (n : ℕ) :
    𝓓^{(n : ℕ∞)}_{K}(W, F) →L[ℂ] compactTestJetSpace (F := F) K n :=
  (compactTestJetCoordinates K n).codRestrict _ (fun f => ⟨f, rfl⟩)

/-- Evaluation of the underlying function of a finite jet. -/
def compactTestJetEval (K : Compacts W) (n : ℕ) (x : W) :
    compactTestJetSpace (F := F) K n →L[ℂ] F :=
  let eval₀ : (W [×0]→L[ℝ] F) →L[ℂ] F :=
    { toFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuousMultilinearCurryFin0 ℝ W F).continuous }
  eval₀.comp ((BoundedContinuousFunction.evalCLM ℂ x).comp
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (n + 1))).comp
      (compactTestJetSpace (F := F) K n).subtypeL))

@[simp]
theorem compactTestJetEval_apply (K : Compacts W) (n : ℕ)
    (f : 𝓓^{(n : ℕ∞)}_{K}(W, F)) (x : W) :
    compactTestJetEval K n x (compactTestJet K n f) = f x := by
  change ContDiffMapSupportedIn.structureMapCLM ℂ (n : ℕ∞) 0 f x 0 = f x
  rw [ContDiffMapSupportedIn.structureMapCLM_zero_apply]
  rfl

/-- Point evaluations alone separate the finite jets of compactly supported tests. -/
theorem compactTestJetEval_separates (K : Compacts W) (n : ℕ)
    (u v : compactTestJetSpace (F := F) K n)
    (h : ∀ x, compactTestJetEval K n x u = compactTestJetEval K n x v) : u = v := by
  obtain ⟨f, hf⟩ := u.property
  obtain ⟨g, hg⟩ := v.property
  obtain rfl : compactTestJet K n f = u := Subtype.ext hf
  obtain rfl : compactTestJet K n g = v := Subtype.ext hg
  congr 1
  ext x
  simpa only [compactTestJetEval_apply] using h x

end Langlands.Analysis
