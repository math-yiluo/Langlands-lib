import Langlands.Analysis.HolomorphicSystemBlocks
import Langlands.Analysis.HolomorphicSystemFullPolydisc

/-! # The holomorphic normal form on a joint monodromy block -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A solution has this form when a monomial multiple is obtained by applying a
holomorphic amplitude to the logarithmic powers of one joint monodromy block. -/
def HasLogarithmicMonodromyNormalForm
    (r : ι → ℝ) (χ : ι → ℂ) (F : logarithmicDomain r → E) : Prop :=
  ∃ (n m : ℕ) (d : ι → ℕ) (N : ι → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (hcomm : ∀ i j, Commute (N i) (N j)) (v : Fin n → ℂ)
    (Q : (ι → ℂ) → (Fin n → ℂ) →L[ℂ] E),
    (∀ i, N i ^ d i = 0) ∧ DifferentiableOn ℂ Q (logarithmicPolydisc r) ∧
    ∀ w (hw : w ∈ logarithmicDomain r),
      Q (coordinateExp w) (monodromyTuplePower χ N d hcomm (logarithmicPeriodParameter w) v) =
        coordinateMonomial m (coordinateExp w) • F ⟨w, hw⟩

variable [DecidableEq ι] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {A : ι → (ι → ℂ) → E →L[ℂ] E} {r : ι → ℝ} {χ : ι → ℂ}

local instance solutionAddCommGroup : AddCommGroup (logarithmicSystemSolutionSpace A r) :=
  Submodule.addCommGroup _

local instance blockAddCommGroup : AddCommGroup (logarithmicSystemJointBlock A r χ) :=
  Submodule.addCommGroup _

private theorem hasLogarithmicMonodromyNormalForm_of_mem_jointBlock_of_growth
    [FiniteDimensional ℂ E] (hr : ∀ i, r i ≤ 0)
    (hA : ∀ i, ContinuousOn (A i) (puncturedPolydisc r))
    (hgrowth : ∀ (n : ℕ) (φ : (Fin n → ℂ) →ₗ[ℂ] logarithmicSystemSolutionSpace A r),
      HasUniformLogarithmicGrowthRate r (restrictedSystemEvaluation φ))
    (hχ : logarithmicSystemJointBlock A r χ ≠ ⊥) (f : logarithmicSystemJointBlock A r χ) :
    HasLogarithmicMonodromyNormalForm r χ (f.val : logarithmicDomain r → E) := by
  let : FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r) :=
    finiteDimensional_logarithmicSystemSolutions A r hA
  let B := logarithmicSystemJointBlock A r χ
  let n := Module.finrank ℂ B
  let V := Fin n → ℂ
  let b : B ≃ₗ[ℂ] V := (Module.finBasis ℂ B).equivFun
  let e : Module.End ℂ B ≃ₐ[ℂ] (V →L[ℂ] V) :=
    (b.conjAlgEquiv ℂ).trans (Module.End.toContinuousLinearMap V)
  let φ : V →ₗ[ℂ] logarithmicSystemSolutionSpace A r := B.subtype.comp b.symm.toLinearMap
  let N (i : ι) := e (logarithmicSystemBlockNilpotent A r χ i)
  have hcomm (i j : ι) : Commute (N i) (N j) :=
    (logarithmicSystemBlockNilpotent_commute A r χ i j).map e
  have hnil (i : ι) : IsNilpotent (N i) :=
    (isNilpotent_logarithmicSystemBlockNilpotent A r χ i).map e
  choose d hd using hnil
  have hone (i : ι) :
      monodromyBlockPower (χ i) (N i) (d i) 1 = e (logarithmicSystemBlockPeriod A r χ i) := by
    rw [monodromyBlockPower_one (logarithmicSystemJointBlock_eigenvalue_ne_zero A r χ hχ i) (hd i),
      ← smul_one_add_logarithmicSystemBlockNilpotent A r χ i
        (logarithmicSystemJointBlock_eigenvalue_ne_zero A r χ hχ i)]
    simp only [map_smul, map_add, map_one, N]
  have htranslate (w : ι → ℂ) (hw : w ∈ logarithmicDomain r) (i : ι) :
      restrictedSystemEvaluation φ (w + logarithmicPeriod (Pi.single i 1)) =
        (restrictedSystemEvaluation φ w).comp (monodromyBlockPower (χ i) (N i) (d i) 1) := by
    ext v
    rw [hone, ContinuousLinearMap.comp_apply, restrictedSystemEvaluation_apply φ hw,
      restrictedSystemEvaluation_apply φ (mapsTo_logarithmicPeriod r (Pi.single i 1) hw)]
    change (↑(φ v) : logarithmicDomain r → E)
        ⟨w + logarithmicPeriod (Pi.single i 1), _⟩ =
      (↑(φ (b (logarithmicSystemBlockPeriod A r χ i (b.symm v)))) : logarithmicDomain r → E) ⟨w, hw⟩
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨m, Q, hQ, hQeq⟩ :=
    exists_holomorphic_logarithmicMonodromyAmplitude_of_uniformGrowth hr hcomm hd
    (differentiableOn_restrictedSystemEvaluation φ) htranslate
    (hgrowth n φ)
  refine ⟨n, m, d, N, hcomm, b f, Q, hd, hQ, fun w hw => ?_⟩
  have h := DFunLike.congr_fun (hQeq w hw) (b f)
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, Submodule.subtype_apply,
    restrictedSystemEvaluation_apply φ hw, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using h

/-- Bounded coefficients on the punctured polydisc give the holomorphic
normal form on each nonzero joint block. -/
theorem hasLogarithmicMonodromyNormalForm_of_mem_jointBlock
    [FiniteDimensional ℂ E] (hr : ∀ i, r i ≤ 0) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i, ContinuousOn (A i) (puncturedPolydisc r))
    (hbound : ∀ z ∈ puncturedPolydisc r, ∀ i, ‖A i z‖ ≤ M)
    (hχ : logarithmicSystemJointBlock A r χ ≠ ⊥) (f : logarithmicSystemJointBlock A r χ) :
    HasLogarithmicMonodromyNormalForm r χ (f.val : logarithmicDomain r → E) := by
  refine hasLogarithmicMonodromyNormalForm_of_mem_jointBlock_of_growth hr hA (fun _ φ => ?_) hχ f
  obtain ⟨C, K, hC, hbound⟩ := hasLogarithmicExponentialGrowth_restrictedSystemEvaluation hM hbound φ
  exact ⟨K, fun _ hs => ⟨C, hC, fun w hw => hbound w (fun i => (hw i).trans (hs i))⟩⟩

/-- Continuity of the coefficients on the full polydisc suffices for the
holomorphic normal form. The growth estimate uses strictly smaller polydiscs. -/
theorem hasLogarithmicMonodromyNormalForm_of_mem_jointBlock_on_polydisc
    [FiniteDimensional ℂ E] (hr : ∀ i, r i ≤ 0)
    (hA : ∀ i, ContinuousOn (A i) (logarithmicPolydisc r))
    (hχ : logarithmicSystemJointBlock A r χ ≠ ⊥) (f : logarithmicSystemJointBlock A r χ) :
    HasLogarithmicMonodromyNormalForm r χ (f.val : logarithmicDomain r → E) :=
  hasLogarithmicMonodromyNormalForm_of_mem_jointBlock_of_growth hr
    (fun i => (hA i).mono fun _ hz j => (hz j).2)
    (fun _ φ => hasUniformLogarithmicGrowthRate_restrictedSystemEvaluation hr hA φ) hχ f

end Langlands.Analysis
