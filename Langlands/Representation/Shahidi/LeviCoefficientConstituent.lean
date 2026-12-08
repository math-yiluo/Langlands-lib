import Langlands.Representation.Shahidi.LeviCoefficientInducingMap
import Langlands.Representation.Whittaker.TwoBlockJacquetFunctionalExtensionProof

/-! # Restriction to generic constituents

Whittaker exactness extends the forms from embedded constituents. Naturality
then transports the local-coefficient identity to their induced family, as
used in the reduction on pp. 103–104 of Shahidi (1984). -/

noncomputable section

open MeasureTheory

namespace Langlands.PadicField.TopologicalData

open GeneralLinear HarmonicAnalysis Shahidi Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- Every standard Whittaker functional extends along an injective map to a
smooth representation of the same general linear group. -/
theorem exists_glFunctional_extension (T : F.TopologicalData) (n : ℕ)
    {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W}
    (a : π.IntertwiningMap σ) (ha : Function.Injective a)
    (hσ : letI := T.topology; IsSmooth σ)
    (ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier)
    (ℓ : letI := T.topology; glFunctionals ψ n π) :
    letI := T.topology
    ∃ L : glFunctionals ψ n σ, L.val.comp a.toLinearMap = ℓ.val := by
  let := T.topology
  let := localCoefficientGammaTopologicalRing T
  let := T.generalLinearTopologicalGroup (n + 1)
  let := T.upperUnipotentNonarchimedean (n + 1)
  let U := upperUnipotent (n + 1) F.Carrier
  let θ := standardCharacter ψ n
  have hθOpen : IsOpen (θ.ker : Set U) :=
    isOpen_ker_of_continuous_complex_character θ (standardCharacterContinuous ψ n).continuous
  have hθ : IsLocallyConstant (fun u : U => (θ u : ℂ)) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro u
    refine ⟨(fun v : U => u⁻¹ * v) ⁻¹' (θ.ker : Set U),
      hθOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · simp
    · intro v hv
      have he : (θ u)⁻¹ * θ v = 1 := by
        simpa only [map_mul, map_inv] using (show θ (u⁻¹ * v) = 1 from hv)
      exact congrArg Units.val (inv_mul_eq_one.mp he).symm
  obtain ⟨L, hL⟩ := functionalsComap_surjective_of_smooth U
    (GeneralLinear.upperUnipotent_isLimitOfCompactSubgroups F T (n + 1)) θ hθ a ha hσ ℓ
  exact ⟨L, congrArg Subtype.val hL⟩

variable {m n : ℕ}
variable {V₁ V₂ W₁ W₂ : Type uV}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
  {σ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁}
  {σ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂}
variable [MeasurableSpace F.Carrier]
variable {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)}
variable {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)}

set_option maxHeartbeats 800000 in
/-- The local coefficient of the ambient pair gives the local coefficient of
the embedded pair for the same measures. -/
theorem isLeviShahidiLocalCoefficient_of_embed (T : F.TopologicalData)
    {ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier}
    (a₁ : π₁.IntertwiningMap σ₁) (a₂ : π₂.IntertwiningMap σ₂)
    (ha₁ : Function.Injective a₁) (ha₂ : Function.Injective a₂)
    (hσ₁ : letI := T.topology; IsSmooth σ₁) (hσ₂ : letI := T.topology; IsSmooth σ₂)
    {C C₀ : RatFunc ℂ}
    (h : T.IsLeviShahidiLocalCoefficient σ₁ σ₂ ψ μ μJ μJ' C)
    (h₀ : T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C₀) :
    T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C := by
  let := T.topology
  refine ⟨h₀.1, fun l₁ hl₁ l₂ hl₂ h₁ h₂ => ?_⟩
  obtain ⟨L₁, hL₁⟩ := T.exists_glFunctional_extension m a₁ ha₁ hσ₁ ψ ⟨l₁, hl₁⟩
  obtain ⟨L₂, hL₂⟩ := T.exists_glFunctional_extension n a₂ ha₂ hσ₂ ψ ⟨l₂, hl₂⟩
  change L₁.val.comp a₁.toLinearMap = l₁ at hL₁
  change L₂.val.comp a₂.toLinearMap = l₂ at hL₂
  have hL₁₀ : L₁.val ≠ 0 := by
    intro hz
    apply h₁
    rw [← hL₁, hz, LinearMap.zero_comp]
  have hL₂₀ : L₂.val ≠ 0 := by
    intro hz
    apply h₂
    rw [← hL₂, hz, LinearMap.zero_comp]
  have hh := h₀.2 l₁ hl₁ l₂ hl₂ h₁ h₂
  rw [← hL₁, ← hL₂] at hh ⊢
  exact T.isLeviShahidiLocalCoefficientFor_pullback a₁ a₂ hσ₁ hσ₂
    (h.2 L₁.val L₁.property L₂.val L₂.property hL₁₀ hL₂₀) hh

end Langlands.PadicField.TopologicalData
