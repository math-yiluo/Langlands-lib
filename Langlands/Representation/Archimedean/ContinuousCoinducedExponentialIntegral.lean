import Langlands.Analysis.CompactlySupportedExponentialIntegral
import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialTwist
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrating exponential twists in the compact picture

Left invariance moves the compact argument from the translated section into the
test function. The whole parameter dependence then lies in one scalar
exponential, with an amplitude supported in the compact translate of the
support of the test function.
-/

namespace Langlands.Archimedean

open ContRepresentation MeasureTheory Set
open scoped Pointwise

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {K : Subgroup G} [CompactSpace K]

local notation "compactK" => isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)

/-- In the translated amplitude, the compact argument acts by left translation
on the test function. -/
noncomputable def compactTranslateAmplitude (f : C(G, ℂ)) (b : C(G, V)) : C(G, C(K, V)) :=
  ContinuousMap.curry
    ⟨fun x => f ((x.2 : G)⁻¹ * x.1) • b x.1,
      (f.continuous.comp (((continuous_subtype_val.comp continuous_snd).inv).mul
        continuous_fst)).smul (b.continuous.comp continuous_fst)⟩

theorem hasCompactSupport_compactTranslateAmplitude (f : C(G, ℂ)) (b : C(G, V))
    (hf : HasCompactSupport f) : HasCompactSupport (compactTranslateAmplitude (K := K) f b) := by
  have hcompact := IsCompact.mul (compactK : IsCompact (K : Set G)) hf
  refine hcompact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hcompact.isClosed)
  intro g hg
  by_contra hout
  apply hg
  ext k
  change f ((k : G)⁻¹ * g) • b g = 0
  have h : (k : G)⁻¹ * g ∉ tsupport f := fun hk =>
    hout ⟨k, k.property, _, hk, mul_inv_cancel_left _ _⟩
  rw [image_eq_zero_of_notMem_tsupport h, zero_smul]

variable [MeasurableSpace G] [BorelSpace G] [CompleteSpace V]
  {P : Subgroup G} {d : ℕ}
  {π : ContRepresentation ℂ P V} {σ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V}
  (hσ : ∀ m : (P ⊓ K : Subgroup G), σ m = π (Subgroup.inclusion inf_le_left m))
  (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hlog : ∀ m : (P ⊓ K : Subgroup G), logP (Subgroup.inclusion inf_le_left m) = 1)
  (hP : IsClosed (P : Set G)) (hπ : Continuous fun x : P × V => π x.1 x.2)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C(G, ℂ)) (hf : HasCompactSupport f)

local notation "SectionSpace" => σ.coindV (subgroupInclusionHom inf_le_right)
local notation "A" => coinducedExponentialTwistCompact hσ hPK logP hlog hP compactK hπ
local notation "s" => coinductionRelativeParameter hPK logP hlog hP compactK

include hf in
omit [CompleteSpace V] in
private theorem integrable_testOrbit (z : Fin d → ℂ) (w : SectionSpace) :
    Integrable (fun g => f g • (A z g w).val) μ := by
  have h := continuous_coinducedExponentialTwistCompact_orbit hσ hPK logP hlog hP compactK hπ z w
  exact (f.continuous.smul (continuous_subtype_val.comp h)).integrable_of_hasCompactSupport
    hf.smul_right

include hf in
private theorem orbitIntegral_apply (z : Fin d → ℂ) (w : SectionSpace) (k : K) :
    (∫ g, f g • (A z g w).val ∂μ) k = ∫ g, f g • (A z g w).val k ∂μ := by
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply] using
    ((ContinuousMap.evalCLM ℂ (M := V) k).integral_comp_comm
      (integrable_testOrbit hσ hPK logP hlog hP hπ μ f hf z w)).symm

include hf in
private theorem orbitIntegral_mem (z : Fin d → ℂ) (w : SectionSpace) :
    (∫ g, f g • (A z g w).val ∂μ) ∈ SectionSpace := by
  rw [mem_coindV]
  intro m k
  rw [orbitIntegral_apply hσ hPK logP hlog hP hπ μ f hf,
    orbitIntegral_apply hσ hPK logP hlog hP hπ μ f hf]
  have hi : Integrable (fun g => f g • (A z g w).val k) μ := by
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply] using
      (ContinuousMap.evalCLM ℂ (M := V) k).integrable_comp
        (integrable_testOrbit hσ hPK logP hlog hP hπ μ f hf z w)
  rw [← (σ m).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul, (A z g w).property m k]

/-- The integrated action on the common compact space of exponential twists. -/
noncomputable def coinducedExponentialTwistOperator (z : Fin d → ℂ) :
    SectionSpace →ₗ[ℂ] SectionSpace :=
  LinearMap.codRestrict _
    { toFun := fun w => ∫ g, f g • (A z g w).val ∂μ
      map_add' := fun w₁ w₂ => by
        simpa only [map_add, Submodule.coe_add, smul_add] using
          integral_add (integrable_testOrbit hσ hPK logP hlog hP hπ μ f hf z w₁)
            (integrable_testOrbit hσ hPK logP hlog hP hπ μ f hf z w₂)
      map_smul' := fun c w => by
        simp only [RingHom.id_apply, map_smul, Submodule.coe_smul, smul_comm (f _) c,
          integral_smul] }
    (orbitIntegral_mem hσ hPK logP hlog hP hπ μ f hf z)

theorem coinducedExponentialTwistOperator_apply (z : Fin d → ℂ) (w : SectionSpace) (k : K) :
    (coinducedExponentialTwistOperator hσ hPK logP hlog hP hπ μ f hf z w).val k =
      ∫ g, f g • (A z g w).val k ∂μ :=
  orbitIntegral_apply hσ hPK logP hlog hP hπ μ f hf z w k

omit [MeasurableSpace G] [BorelSpace G] [CompleteSpace V] in
private theorem twist_apply_at_mul (z : Fin d → ℂ) (w : SectionSpace) (g : G) (k : K) :
    (A z g w).val k = (A z ((k : G) * g) w).val 1 := by
  let e := coinducedExponentialTwistCompactEquiv hσ hPK logP hlog hP compactK hπ z
  change (e.symm w).val ((k : G) * g) = (e.symm w).val ((↑(1 : K) : G) * ((k : G) * g))
  rw [Subgroup.coe_one, one_mul]

/-- The `i`th real induction coordinate, viewed as a continuous complex function. -/
noncomputable def coinductionRelativeComplexCoordinate (i : Fin d) : C(G, ℂ) :=
  ⟨fun g => (s g i : ℂ),
    Complex.continuous_ofReal.comp ((continuous_apply i).comp (s).continuous)⟩

/-- The orbit map of a compact section at parameter zero, evaluated at the identity of `K`. -/
noncomputable def coinducedZeroTwistOrbitAtOne (w : SectionSpace) : C(G, V) :=
  ⟨fun g => (A 0 g w).val 1, (continuous_eval_const (1 : K)).comp
    (continuous_subtype_val.comp
      (continuous_coinducedExponentialTwistCompact_orbit hσ hPK logP hlog hP compactK hπ 0 w))⟩

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- The integrated orbit, expressed using a compactly supported amplitude independent of `z`. -/
theorem coinducedExponentialTwistOperator_eq_exponentialIntegral (z : Fin d → ℂ)
    (w : SectionSpace) :
    (coinducedExponentialTwistOperator hσ hPK logP hlog hP hπ μ f hf z w).val =
      Analysis.exponentialIntegral μ (coinductionRelativeComplexCoordinate hPK logP hlog hP)
        (compactTranslateAmplitude (K := K) f (coinducedZeroTwistOrbitAtOne hσ hPK logP hlog hP hπ w)) z := by
  let b := compactTranslateAmplitude (K := K) f (coinducedZeroTwistOrbitAtOne hσ hPK logP hlog hP hπ w)
  let c : C(G, ℂ) := ⟨fun g => coinductionTwistFactor z (s g),
    (continuous_coinductionTwistFactor z).comp (s).continuous⟩
  have hi : Integrable (fun g => c g • b g) μ :=
    (c.continuous.smul b.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_compactTranslateAmplitude (K := K) f _ hf).smul_left
  ext k
  rw [coinducedExponentialTwistOperator_apply]
  change (∫ g, f g • (A z g w).val k ∂μ) =
    ContinuousMap.evalCLM ℂ (M := V) k (∫ g, c g • b g ∂μ)
  rw [← (ContinuousMap.evalCLM ℂ k).integral_comp_comm hi,
    ← integral_mul_left_eq_self (μ := μ) (fun g => f g • (A z g w).val k) (k : G)⁻¹]
  apply integral_congr_ae
  filter_upwards with g
  rw [twist_apply_at_mul hσ hPK logP hlog hP hπ z w, mul_inv_cancel_left,
    coinducedExponentialTwistCompact_apply hσ hPK logP hlog hP compactK hπ,
    Subgroup.coe_one, one_mul]
  change f ((k : G)⁻¹ * g) • (coinductionTwistFactor z (s g) • (A 0 g w).val 1) =
    coinductionTwistFactor z (s g) • (f ((k : G)⁻¹ * g) • (A 0 g w).val 1)
  exact smul_comm _ _ _

/-- For a fixed compact section, the integrated orbit in `C(K,V)` is entire
in the exponential induction parameter. -/
theorem differentiable_coinducedExponentialTwistOperator (w : SectionSpace) :
    Differentiable ℂ (fun z =>
      (coinducedExponentialTwistOperator hσ hPK logP hlog hP hπ μ f hf z w).val) := by
  simp_rw [coinducedExponentialTwistOperator_eq_exponentialIntegral hσ hPK logP hlog hP hπ μ f hf]
  exact Analysis.differentiable_exponentialIntegral μ _ _
    (hasCompactSupport_compactTranslateAmplitude f _ hf)

end Langlands.Archimedean
