import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSummandTrace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! # Finite-level multiplicity spaces in the Harris quotient -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped CompactlySupported Topology
open Langlands.Analysis Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Analysis.NormalizedAverage
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => normOne σ
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient Λ

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)

local notation "V" => Lp ℂ 2 ν
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "α" => quotientRealAction σ μH ν hν

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [μH.IsHaarMeasure] [CompactSpace (LeftQuotient (rationalSubgroup σ))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints σ)]

/-- In a closed subspace of the level-fixed space, the multiplicity space of an
irreducible real subrepresentation is finite-dimensional. -/
theorem finiteDimensional_levelFixedMultiplicitySpace (J : OpenSubgroup Gf)
    (hJ : IsCompact (J : Set Gf))
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μf : Measure Gf) [μf.IsHaarMeasure]
    (hvol : μf (J : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (E W : Submodule ℂ V) [CompleteSpace W] (hEc : IsClosed (E : Set V))
    (hEJ : E ≤ quotientLevelFixed σ μH ν hν J.toSubgroup)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ a, ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (w₀ : W) (hw₀ : ‖w₀‖ = 1) :
    FiniteDimensional ℂ (multiplicitySpace α E W hW
      (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀) := by
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let β := restrictAction α W hW
  let hinner := inner_quotientRealAction σ μH ν hν
  let M := multiplicitySpace α E W hW hinner hWirr w₀ hw₀
  let : CompleteSpace M :=
    (isClosed_multiplicitySpace α E W hW hinner hWirr w₀ hw₀ hEc).completeSpace_coe
  let T (m : M) := lift α E W hW hinner hWirr w₀ hw₀ m
  have hT (m : M) : (T m).val w₀ = (m : V) :=
    lift_apply_w₀ α E W hW hinner hWirr w₀ hw₀ m
  have hcont (x : V) : Continuous (fun a : G₁ => α a x) :=
    (continuous_quotientRightRegular_apply Λ ν hν.right_invariant x).comp
      (continuous_id.prodMk continuous_const)
  let u := fun a : G₁ => inner ℂ w₀ (β a w₀)
  have hcontW : Continuous (fun a : G₁ => β a w₀) :=
    continuous_induced_rng.mpr (hcont (w₀ : V))
  have hu : Continuous u := continuous_const.inner hcontW
  have hu1 : u 1 = 1 := by
    change inner ℂ w₀ (β 1 w₀) = 1
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w₀, hw₀]
    simp
  have huNear : {a : G₁ | ‖u a - 1‖ < 1 / 2} ∈ 𝓝 (1 : G₁) :=
    ((hu.sub continuous_const).norm.continuousAt).preimage_mem_nhds
      (Iio_mem_nhds (by
        change ‖u 1 - 1‖ < 1 / 2
        rw [hu1, sub_self, norm_zero]
        norm_num))
  obtain ⟨f, hf, hfs, hf1, hfnorm⟩ := exists_normalized_bump μ₁ 1 huNear
  let f₀ : C_c(G₁, ℂ) := ⟨f, hf⟩
  have hfi : Integrable f₀ μ₁ := f.continuous.integrable_of_hasCompactSupport hf
  let c : ℂ := ∫ a, f₀ a * u a ∂μ₁
  have hc : c ≠ 0 := by
    apply integral_smul_ne_zero f₀ u 1 one_ne_zero
    · exact (f.continuous.mul hu).integrable_of_hasCompactSupport hf.mul_right
    · exact hfi
    · exact hf1
    · exact hfnorm
    · intro a ha
      have hnear : ‖u a - 1‖ < 1 / 2 := hfs a ha
      simpa only [norm_one] using hnear.le
  have hnorm (a : G₁) (x : V) : ‖α a x‖ = ‖x‖ :=
    norm_quotientRightRegular_apply Λ ν hν.right_invariant ((a, 1) : H) x
  let hmeas := fun x => (hcont x).aestronglyMeasurable (μ := μ₁)
  let X := integratedIsometricAction μ₁ α hnorm hmeas f₀ hfi
  let S := quotientLevelFixed σ μH ν hν J.toSubgroup
  let inc : M →L[ℂ] S := M.subtypeL.codRestrict S
    (fun m => hEJ (multiplicitySpace_le α E W hW hinner hWirr w₀ hw₀ m.2))
  let B : M →L[ℂ] M := M.subtypeL.adjoint ∘L (X ∘L S.subtypeL) ∘L inc
  have hXc : IsCompactOperator (X ∘L S.subtypeL) :=
    compact_realIntegratedAction_levelFixed σ μH ν hν J hJ μ₁ μf hvol hμ f₀ hfi hnorm hmeas
  have hBc : IsCompactOperator B :=
    (hXc.clm_comp M.subtypeL.adjoint).comp_clm inc
  have hB : B = c • ContinuousLinearMap.id ℂ M := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ y (M.subtypeL.adjoint (X (x : V))) = inner ℂ y (c • x)
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    have hint : Integrable (fun a : G₁ => f₀ a • α a (x : V)) μ₁ :=
      (f.continuous.smul (hcont (x : V))).integrable_of_hasCompactSupport hf.smul_right
    change (innerSL ℂ (y : V)) (∫ a : G₁, f₀ a • α a (x : V) ∂μ₁) = c * inner ℂ y x
    rw [← (innerSL ℂ (y : V)).integral_comp_comm hint]
    calc
      (∫ a : G₁, (innerSL ℂ (y : V)) (f₀ a • α a (x : V)) ∂μ₁) =
          ∫ a : G₁, (f₀ a * u a) * inner ℂ y x ∂μ₁ := by
        apply integral_congr_ae
        filter_upwards with a
        have hTa := (mem_intertwiners.mp (T x).2).2 a w₀
        have ho := inner_intertwiners α E W hW hinner hWirr w₀ hw₀
          (T y).2 (T x).2 w₀ (β a w₀)
        rw [hTa, hT, hT] at ho
        change inner ℂ (y : V) (f₀ a • α a (x : V)) = _
        rw [inner_smul_right, ho]
        change f₀ a * (inner ℂ y x * u a) = (f₀ a * u a) * inner ℂ y x
        ac_rfl
      _ = _ := integral_mul_const _ _
  rw [hB] at hBc
  exact FiniteDimensional.of_isCompactOperator_id ((IsCompactOperator.smul_iff₀ hc).mp hBc)

omit [CompactSpace Q] [SecondCountableTopology Gf] [LocallyCompactSpace Gf] in
/-- The vectors in the real multiplicity space that are fixed by the finite
translations of `J`. -/
def levelFixedMultiplicitySpace (J : Subgroup Gf)
    (E W : Submodule ℂ V) [CompleteSpace W]
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ a, ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (w₀ : W) (hw₀ : ‖w₀‖ = 1) : Submodule ℂ V :=
  multiplicitySpace α E W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀ ⊓
    quotientLevelFixed σ μH ν hν J

/-- Evaluating a real intertwiner at a unit vector identifies the level-fixed
multiplicity space with the level-fixed vectors of the full multiplicity space. -/
theorem multiplicitySpace_inf_levelFixed (J : Subgroup Gf)
    (E W : Submodule ℂ V) [CompleteSpace W] (hEc : IsClosed (E : Set V))
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ a, ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (w₀ : W) (hw₀ : ‖w₀‖ = 1) :
    multiplicitySpace α (E ⊓ quotientLevelFixed σ μH ν hν J) W hW
        (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀ =
      levelFixedMultiplicitySpace σ μH ν hν J E W hW hWirr w₀ hw₀ := by
  let hinner := inner_quotientRealAction σ μH ν hν
  let : CompleteSpace E := hEc.completeSpace_coe
  let : CompleteSpace (E ⊓ quotientLevelFixed σ μH ν hν J : Submodule ℂ V) :=
    (hEc.inter (isClosed_quotientLevelFixed σ μH ν hν J)).completeSpace_coe
  apply Submodule.ext
  intro x
  rw [levelFixedMultiplicitySpace, Submodule.mem_inf, mem_multiplicitySpace, mem_multiplicitySpace]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨⟨T, ⟨fun w => (hT.1 w).1, hT.2⟩, rfl⟩, (hT.1 w₀).2⟩
  · rintro ⟨⟨T, hT, rfl⟩, hxJ⟩
    refine ⟨T, ⟨fun w => ⟨hT.1 w, ?_⟩, hT.2⟩, rfl⟩
    intro j hj
    let b := π ((1, j) : H)
    have hbα (a : G₁) : Commute b (α a) := by
      apply ContinuousLinearMap.ext
      exact quotientRightRegular_real_finite_comm σ μH ν hν a j
    have hTop : IsClosed ((⊤ : Submodule ℂ V) : Set V) := isClosed_univ
    let : CompleteSpace (⊤ : Submodule ℂ V) := hTop.completeSpace_coe
    let I := intertwiners α ⊤ W hW
    let T₀ : I := ⟨T, ⟨fun _ => Submodule.mem_top, hT.2⟩⟩
    let T₁ : I := ⟨b ∘L T, comp_mem_intertwiners α ⊤ W hW hbα
      (fun _ _ => Submodule.mem_top) T₀.2⟩
    have he : T₁ = T₀ :=
      (evalIsometry α ⊤ W hW hinner hWirr w₀ hw₀).injective (hxJ j hj)
    exact congrArg (fun U : I => U.val w) he

end Langlands.Shimura.KottwitzGlobal
