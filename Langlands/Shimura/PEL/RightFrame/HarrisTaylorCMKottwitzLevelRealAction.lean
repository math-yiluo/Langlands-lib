import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Analysis.Local.CompactQuotientHilbertSchmidtProof
import Langlands.Representation.Unitary.InvariantSubspaceDiscreteDecompositionProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzOrbitalProduct
import Langlands.TraceFormula.ProductHaarIntegratedAction

/-! # Compactness of real test actions at a compact open finite level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.DixmierMalliavin Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj CompactlySupported NNReal Pointwise

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => (normOne σ)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient (rationalSubgroup σ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)

local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "V" => Lp ℂ 2 ν

/-- Right translation by the real norm-one factor. -/
def quotientRealAction : G₁ →* (V →L[ℂ] V) :=
  (π).comp (MonoidHom.inl G₁ Gf)

theorem quotientRealAction_mem_levelFixed (J : Subgroup Gf) (a : G₁) {x : V}
    (hx : x ∈ quotientLevelFixed σ μH ν hν J) :
    quotientRealAction σ μH ν hν a x ∈ quotientLevelFixed σ μH ν hν J := by
  intro k hk
  let g : H := (a, 1)
  let l : H := (1, k)
  have hl : π l x = x := hx k hk
  have hc : l * g = g * l := Prod.ext (by change 1 * a = a * 1; simp)
    (by change k * 1 = 1 * k; simp)
  change π l (π g x) = π g x
  rw [← mul_apply_eq_comp, ← map_mul, hc, map_mul, mul_apply_eq_comp, hl]

/-- A real compact test paired with the indicator of the finite level. -/
def realTestAtLevel (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf)) (f : C_c(G₁, ℂ)) :
    C_c(H, ℂ) := by
  let b := cosetIndicator J.toSubgroup (1 : Gf)
  refine ⟨⟨fun g => f g.1 * b g.2, ?_⟩, ?_⟩
  · exact (f.continuous.comp continuous_fst).mul
      ((continuous_cosetIndicator J.toSubgroup J.isOpen 1).comp continuous_snd)
  · change HasCompactSupport (fun g : G₁ × Gf => f g.1 * b g.2)
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.prod (hasCompactSupport_cosetIndicator J.toSubgroup hJ 1)) ?_
    intro g hg
    exact ⟨subset_tsupport _ (fun h => hg (by simp [h])),
      subset_tsupport _ (fun h => hg (mul_eq_zero.mpr (Or.inr h)))⟩

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [μH.IsHaarMeasure] [CompactSpace (LeftQuotient (rationalSubgroup σ))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints σ)]

/-- At the normalized product measure, every real compact test acts by a compact
operator on the closed finite-level fixed space. -/
theorem compact_realIntegratedAction_levelFixed (J : OpenSubgroup Gf)
    (hJ : IsCompact (J : Set Gf)) (μ₁ : Measure G₁) [μ₁.IsHaarMeasure]
    (μf : Measure Gf) [μf.IsHaarMeasure] (hvol : μf (J : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (f : C_c(G₁, ℂ)) (hf : Integrable f μ₁)
    (hNorm : ∀ a (x : V), ‖quotientRealAction σ μH ν hν a x‖ = ‖x‖)
    (hMeas : ∀ x : V, AEStronglyMeasurable (fun a => quotientRealAction σ μH ν hν a x) μ₁) :
    IsCompactOperator ((integratedIsometricAction μ₁ (quotientRealAction σ μH ν hν)
      hNorm hMeas f hf).comp (quotientLevelFixed σ μH ν hν J.toSubgroup).subtypeL) := by
  have hclosed : IsClosed (Λ : Set H) := Subgroup.isClosed_of_discreteTopology
  let : T2Space Q := leftQuotient_t2Space Λ hclosed
  let : ν.Regular := hν.regular
  let : Countable Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Λ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let e := orbitProductCoordinates σ
  have hscale : productHaarScale e μ₁ μf μH = 1 := by
    unfold productHaarScale
    have hfact (m : Measure H) [m.IsHaarMeasure] (hm : m = μH) :
        Measure.haarScalarFactor m μH = 1 := by
      subst m
      exact Measure.haarScalarFactor_self μH
    let : (Measure.map e (μ₁.prod μf)).IsHaarMeasure := e.isHaarMeasure_map _
    exact hfact _ hμ
  let S := quotientLevelFixed σ μH ν hν J.toSubgroup
  let F := realTestAtLevel σ J hJ f
  let b := cosetIndicator J.toSubgroup (1 : Gf)
  let hπnorm := norm_quotientRightRegular_apply Λ ν hν.right_invariant
  let hπcont := continuous_quotientRightRegular_apply Λ ν hν.right_invariant
  let hπmeas := aestronglyMeasurable_quotientRightRegular_apply Λ ν hν.right_invariant μH
  let hIF : Integrable F μH := F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  let B := integratedIsometricAction μH π hπnorm hπmeas F hIF
  have hB := compactQuotientIntegratedHilbertSchmidt Λ hclosed Measure.count μH ν hν
    inferInstance π hπnorm hπmeas (quotientRightRegular_coeFn Λ ν hν.right_invariant) F hIF
  have hEq : (integratedIsometricAction μ₁ (quotientRealAction σ μH ν hν) hNorm hMeas f hf).comp
      S.subtypeL = B.comp S.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    have hb : (∫ g, b g • π (e (1, g)) x.val ∂μf) = x.val := by
      have hb' (g : Gf) : b g • π (e (1, g)) x.val =
          (J : Set Gf).indicator (fun _ => x.val) g := by
        change cosetIndicator J.toSubgroup 1 g • π (e (1, g)) x.val = _
        rw [cosetIndicator_apply, inv_one, one_mul]
        by_cases hg : g ∈ (J : Set Gf)
        · have hg' : g ∈ J.toSubgroup := hg
          rw [ite_eq_left hg', one_smul, indicator_of_mem hg]
          exact x.prop g hg
        · have hg' : g ∉ J.toSubgroup := hg
          rw [ite_eq_right hg', zero_smul, indicator_of_notMem hg]
      simp_rw [hb']
      rw [integral_indicator_const _ J.isOpen.measurableSet, measureReal_def, hvol,
        ENNReal.toReal_one, one_smul]
    have hsplit := productHaarScale_smul_integral e μ₁ μf μH π hπcont hπnorm F hIF f b
      ((continuous_cosetIndicator J.toSubgroup J.isOpen 1).integrable_of_hasCompactSupport
        (hasCompactSupport_cosetIndicator J.toSubgroup hJ 1)) (fun _ _ => rfl) x.val
    have hreal := (one_smul ℝ≥0 (B x.val)).symm.trans (hscale ▸ hsplit)
    exact (hreal.trans (congrArg
      (fun y : V => ∫ a : G₁, f a • π (e (a, 1)) y ∂μ₁) hb)).symm
  rw [hEq]
  exact (hilbertSchmidtCompact V V B hB).comp_clm _

/-- The real action at the compact open finite level decomposes discretely with finite
multiplicities. -/
theorem exists_quotientLevelRealDecomposition (J : OpenSubgroup Gf)
    (hJ : IsCompact (J : Set Gf)) (μ₁ : Measure G₁) [μ₁.IsHaarMeasure]
    (μf : Measure Gf) [μf.IsHaarMeasure] (hvol : μf (J : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH) :
    let S := quotientLevelFixed σ μH ν hν J.toSubgroup
    let π₁ := quotientRealAction σ μH ν hν
    ∃ B : Set (Submodule ℂ V),
      (∀ P ∈ B, P ≤ S ∧ P ≠ ⊥ ∧ IsClosed (P : Set V) ∧
        (∀ (a : G₁), ∀ x ∈ P, π₁ a x ∈ P) ∧
        ∀ W : Submodule ℂ V, W ≤ P → IsClosed (W : Set V) →
          (∀ (a : G₁), ∀ x ∈ W, π₁ a x ∈ W) → W = ⊥ ∨ W = P) ∧
      B.Pairwise (fun P W => P ⟂ W) ∧ (sSup B).topologicalClosure = S ∧
      ∀ P ∈ B, ∀ hP : (∀ (a : G₁), ∀ x ∈ P, π₁ a x ∈ P),
        {W : Submodule ℂ V | W ∈ B ∧ ∃ U : P ≃ₗᵢ[ℂ] W,
          ∀ (a : G₁) (x : P), (U ⟨π₁ a x, hP a x x.2⟩ : V) = π₁ a (U x)}.Finite := by
  intro S π₁
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hNorm (a : G₁) (x : V) : ‖π₁ a x‖ = ‖x‖ :=
    norm_quotientRightRegular_apply Λ ν hν.right_invariant ((a, 1) : H) x
  have hInner (a : G₁) := (LinearMap.norm_map_iff_inner_map_map (π₁ a).toLinearMap).mp (hNorm a)
  have hCont (x : V) : Continuous (fun a : G₁ => π₁ a x) :=
    (continuous_quotientRightRegular_apply Λ ν hν.right_invariant x).comp
      (continuous_id.prodMk continuous_const)
  exact invariantSubspaceDiscreteDecomposition μ₁ π₁ hInner hCont S
    (isClosed_quotientLevelFixed σ μH ν hν J.toSubgroup)
    (fun a x hx => quotientRealAction_mem_levelFixed σ μH ν hν J.toSubgroup a hx)
    (fun f hf => compact_realIntegratedAction_levelFixed σ μH ν hν J hJ μ₁ μf hvol hμ f hf
      hNorm (fun x => (hCont x).stronglyMeasurable.aestronglyMeasurable))

end Langlands.Shimura.KottwitzGlobal
