import Langlands.Endoscopy.Classification.BinaryLeviLevel
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.Representation.Character.CornerTrace
import Mathlib.RingTheory.PiTensorProduct

/-! # Trace of the binary principal series -/

noncomputable section
namespace Langlands.Endoscopy.Classification.BinaryGL
open MeasureTheory GeneralLinear HarmonicAnalysis BaseChange Correspondence PiTensorProduct
open scoped Classical NNReal ENNReal Langlands.PadicField.CanonicalLocalField
universe u

local notation "B" => BlockShape.singletons 2
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

theorem lines_admissible (χ : QuasiCharacter F) (i : Fin 2) : IsAdmissible (lines F χ i) := by
  let ψ := if i = 0 then χ else χ⁻¹
  let c := ψ.toMonoidHom.comp (determinant (n := 1))
  have ho : IsOpen (c.ker : Set (GeneralLinear 1 F.Carrier)) :=
    (AssemblyTwist.isOpen_ker_quasiCharacter F ψ).preimage
      ((LocalFieldData.ofInstances F.Carrier).generalLinearDeterminant 1).continuous
  refine ⟨fun v => ⟨⟨c.ker, ho⟩, ?_⟩, fun _ => by infer_instance⟩
  intro x
  change (c x.val : ℂ) • v = v
  rw [MonoidHom.mem_ker.mp x.property, Units.val_one, one_smul]

/-- The actual Levi tensor on the two character lines. -/
abbrev inducingTensor (χ : QuasiCharacter F) :=
  (B).blockTensor (F := F.Carrier) (V := fun _ => ℂ) (lines F χ)

theorem tensor_admissible (χ : QuasiCharacter F) : IsAdmissible (inducingTensor F χ) :=
  FiniteTensor.isAdmissible_external _ (lines_admissible F χ)

theorem tensor_scalar (χ : QuasiCharacter F) (m : (B).Levi F.Carrier)
    (v : PiTensorProduct ℂ (fun _ : Fin 2 => ℂ)) :
    inducingTensor F χ m v = (χ (leviRatio F.Carrier m) : ℂ) • v := by
  induction v using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | smul_tprod c v =>
    rw [map_smul, smul_comm (χ (leviRatio F.Carrier m) : ℂ) c]
    apply congrArg (c • ·)
    change FiniteTensor.external (lines F χ) m (tprod ℂ v) = _
    rw [FiniteTensor.external_tprod]
    apply (constantBaseRingEquiv (Fin 2) ℂ).injective
    rw [map_smul, constantBaseRingEquiv_tprod, constantBaseRingEquiv_tprod,
      Fin.prod_univ_two, Fin.prod_univ_two]
    change ((χ (determinant (m 0)) : ℂ) * v 0) *
        ((((χ (determinant (m 1)))⁻¹ : ℂˣ) : ℂ) * v 1) =
      (χ (determinant (m 0) / determinant (m 1)) : ℂ) * (v 0 * v 1)
    rw [map_div, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    ring

theorem tensor_fixed_rank (χ : QuasiCharacter F) {U : OpenSubgroup F.Carrierˣ}
    (hχ : ∀ x ∈ U, χ x = 1) :
    Module.finrank ℂ (fixedVectors (inducingTensor F χ) (leviLevel U).toSubgroup) = 1 := by
  have he : fixedVectors (inducingTensor F χ) (leviLevel U).toSubgroup = ⊤ := by
    apply top_unique
    intro v _ m
    change inducingTensor F χ m.val v = v
    rw [tensor_scalar, hχ _ m.property.1, Units.val_one, one_smul]
  rw [he, finrank_top, (constantBaseRingEquiv (Fin 2) ℂ).toLinearEquiv.finrank_eq,
    Module.finrank_self]

section Levi
variable [MeasurableSpace ((B).Levi F.Carrier)] [BorelSpace ((B).Levi F.Carrier)]
    (μ : Measure ((B).Levi F.Carrier)) [μ.IsHaarMeasure]

open Hecke.TestFunction

theorem translate_trace (χ : QuasiCharacter F) {U : OpenSubgroup F.Carrierˣ}
    (hχ : ∀ x ∈ U, χ x = 1) (a b : F.Carrierˣ) :
    Character.distribution μ (inducingTensor F χ) (tensor_admissible F χ)
      (leftTranslate (diagLevi a b) (leviTest U)) =
        (χ (a / b) : ℂ) * (μ.real (leviLevel U : Set ((B).Levi F.Carrier)) : ℂ) := by
  rw [distribution_leftTranslate_of_scalar μ _ _ _ _ (tensor_scalar F χ _), leviRatio_diag,
    leviTest, Character.distribution_subgroupIndicator, tensor_fixed_rank F χ hχ,
    Nat.cast_one, mul_one]

theorem constantTerm_trace [MeasurableSpace (GeneralLinear 2 F.Carrier)]
    [BorelSpace (GeneralLinear 2 F.Carrier)] (χ : QuasiCharacter F)
    {U : OpenSubgroup F.Carrierˣ} (hu : U ≤ unitLevel F.Carrier) (hχ : ∀ x ∈ U, χ x = 1)
    {t : F.Carrierˣ} (hp : SmallShell (shell U t) t) {z : ℂ}
    {f : SchwartzBruhat (GeneralLinear 2 F.Carrier)} (hf : TriangularValues (shell U t) z f)
    (hk : ∀ k ∈ standardMaximalCompact F.Carrier 2, ∀ g, f (k⁻¹ * g * k) = f g) :
    Character.distribution μ (inducingTensor F χ) (tensor_admissible F χ)
      (normalizedParabolicConstantTerm F.Carrier B f) =
      (factor t : ℂ) * z * (μ.real (leviLevel U : Set ((B).Levi F.Carrier)) : ℂ) *
        ((χ t : ℂ) + (χ t : ℂ)⁻¹) := by
  rw [constantTerm_translates hu hp hf hk, map_smul, map_add, translate_trace F μ χ hχ,
    translate_trace F μ χ hχ, div_one, one_div, map_inv, Units.val_inv_eq_inv_val, smul_eq_mul]
  ring

end Levi

attribute [local instance] glMeas glBorel

/-- Change from the compact-normalized Haar measure to the given Haar measure. -/
theorem distribution_scale (μ μ₀ : Measure (GeneralLinear 2 F.Carrier)) [μ.IsHaarMeasure]
    [μ₀.IsHaarMeasure] (hμ₀ : μ₀ (standardMaximalCompact F.Carrier 2) = 1)
    (χ : QuasiCharacter F) (ha : IsAdmissible (series F χ))
    (f : SchwartzBruhat (GeneralLinear 2 F.Carrier)) :
    Character.distribution μ (series F χ) ha f =
      compactVolume F μ * Character.distribution μ₀ (series F χ) ha f := by
  obtain ⟨c,_,rfl⟩ := exists_eq_smul_of_isHaarMeasure μ μ₀
  have he : compactVolume F (c • μ₀) = (c : ℂ) := by
    change ((c • μ₀).real (standardMaximalCompact F.Carrier 2 : Set (GeneralLinear 2 F.Carrier)) : ℂ) = _
    rw [measureReal_nnreal_smul_apply, measureReal_def, hμ₀, ENNReal.toReal_one, mul_one]
  rw [he, distribution_smul_measure]

theorem transfer_cancellation {V r z n : ℂ} (hv : V ≠ 0) (hr : r ≠ 0) (hn : n * z = 1) (y : ℂ) :
    2 * (V * (r * (n / (2 * r * V)) * z * y)) = y := by
  calc
    _ = n * z * y := by field_simp
    _ = y := by rw [hn, one_mul]

set_option maxHeartbeats 1000000 in
/-- The ordinary principal trace, including both Haar and reflection normalizations. -/
theorem principal_trace (μ : Measure (GeneralLinear 2 F.Carrier)) [μ.IsHaarMeasure]
    (χ : QuasiCharacter F) (ha : IsAdmissible (series F χ))
    {U : OpenSubgroup F.Carrierˣ} (hu : U ≤ unitLevel F.Carrier) (hχ : ∀ x ∈ U, χ x = 1)
    {t : F.Carrierˣ} (hp : SmallShell (shell U t) t)
    {f : SchwartzBruhat (GeneralLinear 2 F.Carrier)}
    (hf : TriangularValues (shell U t) (transferScalar F μ U t) f)
    (hk : ∀ k ∈ standardMaximalCompact F.Carrier 2, ∀ g, f (k⁻¹ * g * k) = f g) :
    (2 : ℂ) * Character.distribution μ (series F χ) ha f = (χ t : ℂ) + (χ t : ℂ)⁻¹ := by
  let : MeasurableSpace ((B).Levi F.Carrier) := borel _
  have : BorelSpace ((B).Levi F.Carrier) := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts (GeneralLinear 2 F.Carrier) :=
    { carrier := standardMaximalCompact F.Carrier 2
      isCompact' := isCompact_standardMaximalCompact F.Carrier 2
      interior_nonempty' := by
        rw [(isOpen_standardMaximalCompact F.Carrier 2).interior_eq]
        exact ⟨1, (standardMaximalCompact F.Carrier 2).one_mem⟩ }
  let M : TopologicalSpace.PositiveCompacts ((B).Levi F.Carrier) :=
    { carrier := leviMax F.Carrier
      isCompact' := leviMax_compact
      interior_nonempty' := by
        rw [(leviMax F.Carrier).isOpen.interior_eq]
        exact ⟨1, (leviMax F.Carrier).one_mem⟩ }
  let μ₀ := Measure.haarMeasure K
  let τ := Measure.haarMeasure M
  have hμ₀ : μ₀ (standardMaximalCompact F.Carrier 2) = 1 := Measure.haarMeasure_self (K₀ := K)
  have hτ : τ (leviMax F.Carrier) = 1 := Measure.haarMeasure_self (K₀ := M)
  have hv : Character.distribution μ₀ (series F χ) ha f =
      Character.distribution τ (inducingTensor F χ) (tensor_admissible F χ)
        (normalizedParabolicConstantTerm F.Carrier B f) :=
    InducedRotationCosetTrace.distribution_normalizedProductInduced B (V := fun _ => ℂ)
      (lines F χ) (lines_admissible F χ) μ₀ hμ₀ τ hτ f
  rw [distribution_scale F μ μ₀ hμ₀ χ ha, hv, constantTerm_trace F τ χ hu hχ hp hf hk]
  exact transfer_cancellation (compactVolume_ne F μ)
    (Complex.ofReal_ne_zero.mpr (factor_pos hp.small).ne') (leviLevel_volume τ hτ U) _

end Langlands.Endoscopy.Classification.BinaryGL
