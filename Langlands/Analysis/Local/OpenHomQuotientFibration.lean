import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof

/-! # Quotient masses along group homomorphisms -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

section Descend

variable {G D : Type*} [Group G] [Group D]

/-- The map from left cosets induced by a group homomorphism that
annihilates the subgroup. -/
def leftQuotientDescendHom (f : G →* D) (K : Subgroup G) (hK : K ≤ f.ker) :
    LeftQuotient K → D :=
  descend K f fun x g => by
    rw [map_mul, MonoidHom.mem_ker.mp (hK x.property), one_mul]

@[simp] theorem leftQuotientDescendHom_mk (f : G →* D) (K : Subgroup G)
    (hK : K ≤ f.ker) (x : G) :
    leftQuotientDescendHom f K hK (leftQuotientMap K x) = f x := rfl

theorem continuous_leftQuotientDescendHom [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace D] (f : G →* D) (K : Subgroup G) (hK : K ≤ f.ker)
    (hf : Continuous f) : Continuous (leftQuotientDescendHom f K hK) :=
  (leftQuotient_isOpenQuotientMap K).isQuotientMap.continuous_iff.mpr hf

/-- The kernel in a subgroup preimage is the ambient kernel viewed inside that preimage. -/
theorem ker_subgroupComap_eq (f : G →* D) (Δ : Subgroup D) :
    (f.subgroupComap Δ).ker = f.ker.subgroupOf (Δ.comap f) := by
  ext x
  exact ⟨fun hx => congrArg Subtype.val (MonoidHom.mem_ker.mp hx),
    fun hx => MonoidHom.mem_ker.mpr
      (Subtype.ext (MonoidHom.mem_ker.mp (show x.val ∈ f.ker from hx)))⟩

end Descend

section Mass

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (f : G →* D) (Δ : Subgroup D)

local notation "K" => f.ker
local notation "H" => Δ.comap f
local notation "K₀" => f.ker.subgroupOf (Δ.comap f)
local notation "eK" => HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv (f.ker_le_comap Δ)
local notation "qK₀" =>
  leftQuotientDescendHom (f.subgroupComap Δ) (f.ker.subgroupOf (Δ.comap f))
    (le_of_eq (Eq.symm (ker_subgroupComap_eq f Δ)))

variable [MeasurableSpace f.ker] [BorelSpace f.ker]
  [MeasurableSpace (Δ.comap f)] [BorelSpace (Δ.comap f)]
  [MeasurableSpace Δ] [BorelSpace Δ]
  [MeasurableSpace (f.ker.subgroupOf (Δ.comap f))] [BorelSpace (f.ker.subgroupOf (Δ.comap f))]
  [MeasurableSpace (LeftQuotient f.ker)] [BorelSpace (LeftQuotient f.ker)]
  [MeasurableSpace (LeftQuotient (f.ker.subgroupOf (Δ.comap f)))]
  [BorelSpace (LeftQuotient (f.ker.subgroupOf (Δ.comap f)))]
  [MeasurableSpace (LeftQuotient (Δ.comap f))] [BorelSpace (LeftQuotient (Δ.comap f))]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  {μG : Measure G} {μD : Measure D} [IsFiniteMeasureOnCompacts μG]
  [IsFiniteMeasureOnCompacts μD]
  {μK : Measure f.ker} [μK.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μK] [μK.IsOpenPosMeasure]
  {μH : Measure (Δ.comap f)} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  {μK₀ : Measure (f.ker.subgroupOf (Δ.comap f))}
  [μK₀.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μK₀]
  {μΔ : Measure Δ} [μΔ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μΔ] [μΔ.IsOpenPosMeasure]
  {νK : Measure (LeftQuotient f.ker)} {νK₀ : Measure (LeftQuotient (f.ker.subgroupOf (Δ.comap f)))}
  {νH : Measure (LeftQuotient (Δ.comap f))} {νΔ : Measure (LeftQuotient Δ)}

/-- Weil measures along the kernel and its copy in the preimage of a closed
subgroup normalize the quotient by that preimage. -/
theorem IsCompatible.measure_univ_comap_eq_of_kernel
    (hf : Continuous f) (hΔ : IsClosed (Δ : Set D))
    (hμK : Measure.map (eK : K₀ → K) μK₀ = μK)
    (hνK : IsCompatible K μG μK νK) (hνK₀ : IsCompatible K₀ μH μK₀ νK₀)
    (hνH : IsCompatible H μG μH νH) (hνΔ : IsCompatible Δ μD μΔ νΔ)
    (hD : νK.map (leftQuotientDescendHom f K le_rfl) = μD)
    (hΔ' : νK₀.map qK₀ = μΔ) :
    νH Set.univ = νΔ Set.univ := by
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage hf
  have hH : IsClosed (H : Set G) := hΔ.preimage hf
  let _ : LocallyCompactSpace H := hH.locallyCompactSpace
  let _ : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hK₀ : IsClosed (K₀ : Set H) := hK.preimage continuous_subtype_val
  let qK := leftQuotientDescendHom f K le_rfl
  have hqK : Measurable qK := (continuous_leftQuotientDescendHom f K le_rfl hf).measurable
  have hfΔ : Continuous (f.subgroupComap Δ) := (hf.comp continuous_subtype_val).subtype_mk _
  have hqK₀ : Measurable qK₀ :=
    (continuous_leftQuotientDescendHom _ _ _ hfΔ).measurable
  obtain ⟨ρK₀, -, hρK₀, -⟩ := exists_continuous_isNormalizingFunction K hK μK
  obtain ⟨ρΔ₀, -, hρΔ₀, -⟩ := exists_continuous_isNormalizingFunction Δ hΔ μΔ
  let ρK : G → ℝ≥0∞ := fun x => ρK₀ x
  let ρΔ : D → ℝ≥0∞ := fun x => ρΔ₀ x
  have hρK : IsNormalizingFunction K μK ρK := hρK₀
  have hρΔ : IsNormalizingFunction Δ μΔ ρΔ := hρΔ₀
  let ρH : G → ℝ≥0∞ := fun x => ρK x * ρΔ (f x)
  have hρHm : Measurable ρH := hρK.measurable.mul (hρΔ.measurable.comp hf.measurable)
  have havg (x : G) :
      quotientAverageENNReal K μK ρH (leftQuotientMap K x) = ρΔ (f x) := by
    rw [leftQuotientMap_apply, quotientAverageENNReal_mk]
    have he (k : K) : ρH (k.val * x) = ρK (k.val * x) * ρΔ (f x) := by
      simp only [ρH, map_mul, MonoidHom.mem_ker.mp k.property, one_mul]
    have hm : Measurable (fun k : K => ρK (k.val * x)) :=
      hρK.measurable.comp (continuous_subtype_val.mul_const x).measurable
    simp_rw [he]
    rw [lintegral_mul_const _ hm, hρK.lintegral_eq_one, one_mul]
  have hρH : IsNormalizingFunction H μH ρH := by
    refine ⟨hρHm, fun x => ?_⟩
    have hm : Measurable (fun h : H => ρH (h.val * x)) :=
      hρHm.comp (continuous_subtype_val.mul_const x).measurable
    have hφ : Measurable (fun d : Δ => ρΔ (d.val * f x)) :=
      hρΔ.measurable.comp (continuous_subtype_val.mul_const (f x)).measurable
    rw [hνK₀.lintegral_eq_lintegral_quotientAverageENNReal hK₀ _ hm,
      ← hρΔ.lintegral_eq_one (f x), ← hΔ', lintegral_map hφ hqK₀]
    apply lintegral_congr
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      rw [quotientAverageENNReal_mk]
      change (∫⁻ k : K₀, ρH (((k.val * a : H) : G) * x) ∂μK₀) =
        ρΔ (f a.val * f x)
      rw [← map_mul, ← havg (a.val * x), leftQuotientMap_apply,
        quotientAverageENNReal_mk, ← hμK]
      have hm' : Measurable (fun k : K => ρH (k.val * (a.val * x))) :=
        hρHm.comp (continuous_subtype_val.mul_const (a.val * x)).measurable
      let j := eK
      have hj : Measurable (j : K₀ → K) := j.continuous.measurable
      rw [lintegral_map hm' hj]
      exact lintegral_congr fun k => congrArg ρH (mul_assoc ((k : H) : G) a.val x)
  calc
    νH Set.univ = ∫⁻ x, ρH x ∂μG := by
      simpa only [lintegral_one, one_mul] using
        hνH.lintegral_eq_lintegral_mul_comp hH hρH (φ := fun _ => 1) measurable_one
    _ = ∫⁻ q, ρΔ (qK q) ∂νK := by
      rw [hνK.lintegral_eq_lintegral_quotientAverageENNReal hK ρH hρHm]
      apply lintegral_congr
      intro q
      induction q using Quotient.inductionOn with
      | h a => exact havg a
    _ = ∫⁻ d, ρΔ d ∂μD := by
      rw [← hD, lintegral_map hρΔ.measurable hqK]
    _ = νΔ Set.univ := by
      symm
      simpa only [lintegral_one, one_mul] using
        hνΔ.lintegral_eq_lintegral_mul_comp hΔ hρΔ (φ := fun _ => 1) measurable_one

end Mass

end Langlands.QuotientIntegration
