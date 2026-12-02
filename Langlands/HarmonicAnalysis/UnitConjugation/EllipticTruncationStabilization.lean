import Langlands.Analysis.Local.UnitNormCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticConjugatorSupport

/-! # Stabilization of compact truncations on regular elliptic parameter sets -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory QuotientIntegration Set _root_.Topology
open scoped ENNReal

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A]

local notation "Q" => (Aˣ ⧸ Subgroup.center Aˣ)
local notation "γ" => centralQuotientConjugation F (A := A)

include F in
omit [CharZero F] [IsSemisimpleRing A] in
private theorem centralQuotient_t1Space : T1Space Q := by
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : T2Space Aˣ := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := F) (A := A)).isEmbedding.t2Space
  apply QuotientGroup.t1Space_iff.mpr
  have hset : (Subgroup.center Aˣ : Set Aˣ) = ⋂ a : Aˣ, {b | a * b = b * a} := by
    ext b
    simp [Subgroup.mem_center_iff]
  rw [hset]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

omit [CharZero F] [IsSemisimpleRing A] in
private theorem isLocallyConstant_setIntegral_centralQuotientConjugation
    [MeasurableSpace Q] (ν : Measure Q) (h : SchwartzBruhat A)
    (S : Set Q) (hS : IsCompact S) (hSm : MeasurableSet S) :
    IsLocallyConstant (fun y : A => ∫ q in S, h (γ q y) ∂ν) := by
  let H (p : A × Q) : ℂ := h (γ p.2 p.1)
  have hH : IsLocallyConstant H := h.locallyConstant.comp_continuous
    ((continuous_centralQuotientConjugation F).comp continuous_swap)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have hEq : ∀ᶠ z in 𝓝 y, ∀ q ∈ S, h (γ q z) = h (γ q y) := by
    apply hS.eventually_forall_of_forall_eventually
    intro q _
    have h₁ := hH.eventually_eq (y, q)
    have ht : Tendsto (fun p : A × Q => (y, p.2)) (𝓝 (y, q)) (𝓝 (y, q)) :=
      (continuous_const.prodMk continuous_snd).tendsto (y, q)
    have h₂ := ht.eventually h₁
    filter_upwards [h₁, h₂] with p hp hp'
    exact hp.trans hp'.symm
  filter_upwards [hEq] with z hz
  exact setIntegral_congr_fun hSm hz

private theorem compact_forward_conjugator_support (h : SchwartzBruhat A)
    (K : Set A) (hK : IsCompact K)
    (hEll : K ⊆ {y | y ∈ regularSet F A ∧ IsEllipticElement y}) :
    ∃ S : Set Q, IsCompact S ∧ ∀ y ∈ K, ∀ q : Q, h (γ q y) ≠ 0 → q ∈ S := by
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  obtain ⟨S, hS, hs⟩ := ellipticConjugatorSupport F A K hK hEll h
  refine ⟨Inv.inv '' S, hS.image continuous_inv, fun y hy q hq => ?_⟩
  exact ⟨q⁻¹, hs y hy q⁻¹ (by simpa only [inv_inv] using hq), inv_inv q⟩

/-- For regular elliptic parameters, the full adjoint average of a test is
locally constant on compact parameter sets and agrees there with all sufficiently
large compact-exhaustion truncations. -/
def EllipticTruncationStabilizationStatement : Prop :=
  have := ‹CharZero F›;
  have := ‹IsSemisimpleRing A›;
  ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [IsFiniteMeasureOnCompacts ν]
    (h : SchwartzBruhat A) (C : CompactExhaustion Q) (K : Set A), IsCompact K →
    K ⊆ {y | y ∈ regularSet F A ∧ IsEllipticElement y} →
    (∀ y ∈ K, Integrable (fun q : Q => h (γ q y)) ν) ∧
    IsLocallyConstant (fun y : K => ∫ q, h (γ q (y : A)) ∂ν) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ K,
      (∫ q in C n, h (γ q y) ∂ν) = ∫ q, h (γ q y) ∂ν) ∧
    ∃ b : ℝ, ∀ n, ∀ y ∈ K, ‖∫ q in C n, h (γ q y) ∂ν‖ ≤ b

theorem ellipticTruncationStabilization : EllipticTruncationStabilizationStatement F A := by
  intro _ _ ν _ h C K hK hEll
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : T1Space Q := centralQuotient_t1Space F A
  obtain ⟨S, hS, hs⟩ := compact_forward_conjugator_support F A h K hK hEll
  have hEq (D : Set Q) (hD : S ⊆ D) (y : A) (hy : y ∈ K) :
      (∫ q in D, h (γ q y) ∂ν) = ∫ q, h (γ q y) ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq =>
      not_ne_iff.mp fun hn => hq (hD (hs y hy q hn))
  have hLoc : IsLocallyConstant (fun y : K => ∫ q in S, h (γ q (y : A)) ∂ν) :=
    (isLocallyConstant_setIntegral_centralQuotientConjugation F A ν h S hS
      hS.isClosed.measurableSet).comp_continuous continuous_subtype_val
  have hLocEq : (fun y : K => ∫ q in S, h (γ q (y : A)) ∂ν) =
      (fun y : K => ∫ q, h (γ q (y : A)) ∂ν) := funext fun y => hEq S Subset.rfl y y.property
  obtain ⟨N, hN⟩ := C.exists_superset_of_isCompact hS
  refine ⟨?_, hLocEq ▸ hLoc, ⟨N, fun n hn y hy => hEq (C n) (hN.trans (C.subset hn)) y hy⟩, ?_⟩
  · intro y hy
    apply Continuous.integrable_of_hasCompactSupport
    · exact h.continuous.comp ((continuous_centralQuotientConjugation F).comp
        (continuous_id.prodMk continuous_const))
    · exact HasCompactSupport.of_support_subset_isCompact hS fun q hq => hs y hy q hq
  · have hcont := h.continuous.comp (continuous_centralQuotientConjugation F)
    obtain ⟨b, hb⟩ := (hS.prod hK).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max b 0 * ν.real S, fun n y hy => ?_⟩
    have hfin : (ν.restrict (C n)) S < ∞ :=
      (Measure.restrict_le_self S).trans_lt hS.measure_lt_top
    have hEqS : (∫ q in S, h (γ q y) ∂ν.restrict (C n)) =
        ∫ q in C n, h (γ q y) ∂ν :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
        by_contra hn
        exact hq (hs y hy q hn)
    rw [← hEqS]
    exact (norm_setIntegral_le_of_norm_le_const hfin fun q hq =>
      (hb (q, y) ⟨hq, hy⟩).trans (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hS.measure_ne_top (Measure.restrict_le_self S)) (le_max_right _ _))

/-- A test supported on the regular elliptic locus pairs the adjoint average
with the full, pointwise absolutely convergent orbital average. -/
theorem integral_centralQuotientConjugation_of_elliptic_support
    [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace A] [BorelSpace A]
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (h f : SchwartzBruhat A)
    (hf : support (f : A → ℂ) ⊆ {y | y ∈ regularSet F A ∧ IsEllipticElement y}) :
    (∫ q, ∫ y, f y * h (γ q y) ∂μ ∂ν) = ∫ y, (∫ q, h (γ q y) ∂ν) * f y ∂μ := by
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : SecondCountableTopology Aˣ := hv.isEmbedding.secondCountableTopology
  have : T1Space Q := centralQuotient_t1Space F A
  have hK : IsCompact (support (f : A → ℂ)) := f.hasCompactSupport.of_isClosed_subset
    (f.locallyConstant.isClopen_fiber 0).compl.isClosed (subset_tsupport _)
  obtain ⟨S, hS, hs⟩ := compact_forward_conjugator_support F A h _ hK hf
  let J (p : Q × A) : ℂ := f p.2 * h (γ p.1 p.2)
  have hJ : Continuous J := (f.continuous.comp continuous_snd).mul
    (h.continuous.comp (continuous_centralQuotientConjugation F))
  have hJc : HasCompactSupport J := by
    apply HasCompactSupport.of_support_subset_isCompact (hS.prod hK)
    intro p hp
    have ⟨hy, hq⟩ := mul_ne_zero_iff.mp (mem_support.mp hp)
    exact ⟨hs p.2 hy p.1 hq, hy⟩
  have hi : Integrable J (ν.prod μ) := hJ.integrable_of_hasCompactSupport hJc
  calc
    _ = ∫ p, J p ∂ν.prod μ := (integral_prod J hi).symm
    _ = ∫ y, ∫ q, f y * h (γ q y) ∂ν ∂μ := integral_prod_symm J hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_const_mul, mul_comm]

/-- An explicit compact exhaustion for the adjoint action is obtained from the
finite algebra norm. -/
def centralQuotientNormExhaustion : CompactExhaustion Q := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  let : ProperSpace A := FiniteDimensional.proper F A
  exact unitQuotientNormExhaustion (Subgroup.center Aˣ)

end Langlands.HarmonicAnalysis.UnitConjugation
