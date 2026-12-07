import Langlands.BaseChange.NormalizedParabolicConstantTerm
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.BaseChange.TwoBlockTwistedOrbitalDescentStatement
import Langlands.AllField.Group.GL.NormalizedCharacterSupplement

/-! # The normalized constant term of the unit of the spherical Hecke algebra -/

noncomputable section

open MeasureTheory Set

namespace Langlands.BaseChange

open GeneralLinear TwistedVanDijk HarmonicAnalysis

universe u

section Unit

variable (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)

/-- For `u` in the unipotent radical, `m u` is integral exactly when the blocks of `m` and
`u` are integral. -/
theorem leviEmbedding_mul_radical_mem_standardMaximalCompact_iff (m : B.Levi E)
    (u : B.unipotentRadical E) :
    B.leviEmbedding E m * ((u : B.parabolic E) : GeneralLinear n E) ∈
        standardMaximalCompact E n ↔
      m ∈ (leviIntegralCompacts E B : Set (B.Levi E)) ∧
        ((u : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n := by
  rw [coe_leviIntegralCompacts]
  have hU : ((u : B.parabolic E) : GeneralLinear n E) ∈ B.unipotentSubgroup E :=
    ⟨u, u.property, rfl⟩
  exact leviEmbedding_mul_mem_integralGL_iff B m ⟨_, hU⟩

/-- The half modulus is trivial on the integral points of the Levi. -/
theorem leviHalfModulus_eq_one_of_mem_leviIntegralCompacts (m : B.Levi E)
    (hm : m ∈ (leviIntegralCompacts E B : Set (B.Levi E))) :
    (LocalFieldData.ofInstances E).leviHalfModulus B m = 1 := by
  let T := LocalFieldData.ofInstances E
  rw [coe_leviIntegralCompacts] at hm
  have hNorm : m ∈ T.normOneLevi B := by
    rw [T.mem_normOneLevi]
    intro i
    exact T.determinantNorm_eq_one_of_mem_compact (B.size i) (standardMaximalCompact E (B.size i))
      (isCompact_standardMaximalCompact E (B.size i)) (m i) (hm i)
  exact (T.leviHalfModulus_eq_one B m).mpr (T.normOneLevi_le_ker_leviModulus B hNorm)

variable [MeasurableSpace (standardMaximalCompact E n)] [BorelSpace (standardMaximalCompact E n)]
  [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]

/-- The normalized constant term of the characteristic function of `GL_n(𝒪_E)` is the
characteristic function of the integral points of the Levi. -/
theorem normalizedParabolicConstantTerm_unit (φ : SchwartzBruhat (GeneralLinear n E))
    (hφ : ⇑φ = (standardMaximalCompact E n : Set (GeneralLinear n E)).indicator 1) :
    ⇑(normalizedParabolicConstantTerm E B φ) =
      (leviIntegralCompacts E B : Set (B.Levi E)).indicator 1 := by
  funext m
  rw [normalizedParabolicConstantTerm_apply]
  let K := standardMaximalCompact E n
  have hconj (u : B.unipotentRadical E) (k : K) :
      φ ((k : GeneralLinear n E)⁻¹ * B.leviEmbedding E m *
          ((u : B.parabolic E) : GeneralLinear n E) * k) =
        (K : Set (GeneralLinear n E)).indicator 1
          (B.leviEmbedding E m * ((u : B.parabolic E) : GeneralLinear n E)) := by
    rw [hφ]
    have hmem : (k : GeneralLinear n E)⁻¹ * B.leviEmbedding E m *
          ((u : B.parabolic E) : GeneralLinear n E) * k ∈ K ↔
        B.leviEmbedding E m * ((u : B.parabolic E) : GeneralLinear n E) ∈ K := by
      constructor
      · intro h
        have h' := K.mul_mem (K.mul_mem k.property h) (K.inv_mem k.property)
        simpa [mul_assoc] using h'
      · intro h
        have h' := K.mul_mem (K.mul_mem (K.inv_mem k.property) h) k.property
        simpa [mul_assoc] using h'
    by_cases h : B.leviEmbedding E m * ((u : B.parabolic E) : GeneralLinear n E) ∈ K
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mpr h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hmem.mp h'))]
  simp_rw [hconj, integral_const, probReal_univ, one_smul]
  by_cases hm : m ∈ (leviIntegralCompacts E B : Set (B.Levi E))
  · rw [indicator_of_mem hm, leviHalfModulus_eq_one_of_mem_leviIntegralCompacts E B m hm,
      Units.val_one, one_mul]
    have hind : (fun u : B.unipotentRadical E =>
        (K : Set (GeneralLinear n E)).indicator (1 : GeneralLinear n E → ℂ)
          (B.leviEmbedding E m * ((u : B.parabolic E) : GeneralLinear n E))) =
        {u : B.unipotentRadical E |
          ((u : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n}.indicator 1 := by
      funext u
      have hiff := leviEmbedding_mul_radical_mem_standardMaximalCompact_iff E B m u
      by_cases hu : ((u : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n
      · rw [indicator_of_mem (hiff.mpr ⟨hm, hu⟩), indicator_of_mem (show u ∈ _ from hu)]
        rfl
      · rw [indicator_of_notMem (fun h => hu (hiff.mp h).2),
          indicator_of_notMem (show u ∉ _ from hu)]
    have hmeas : MeasurableSet {u : B.unipotentRadical E |
        ((u : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n} :=
      ((isOpen_standardMaximalCompact E n).preimage
        (continuous_subtype_val.comp continuous_subtype_val)).measurableSet
    rw [hind]
    refine (integral_indicator_const (μ := standardRadicalHaar E B) (1 : ℂ) hmeas).trans ?_
    rw [measureReal_def, standardRadicalHaar_radicalCompact, ENNReal.toReal_one, one_smul]
    rfl
  · rw [indicator_of_notMem hm]
    have hzero : (fun u : B.unipotentRadical E =>
        (K : Set (GeneralLinear n E)).indicator (1 : GeneralLinear n E → ℂ)
          (B.leviEmbedding E m * ((u : B.parabolic E) : GeneralLinear n E))) = 0 := by
      funext u
      rw [indicator_of_notMem (fun h =>
        hm ((leviEmbedding_mul_radical_mem_standardMaximalCompact_iff E B m u).mp h).1)]
      rfl
    rw [hzero]
    simp

end Unit

section Statement

/-- The normalized constant term along a standard parabolic of a nonarchimedean local field
`E` sends the characteristic function of `GL_n(𝒪_E)` to the characteristic function of the
integral points `∏ᵢ GL_{nᵢ}(𝒪_E)` of the Levi, for the probability Haar measure on
`GL_n(𝒪_E)` and the Haar measure giving the integral points of the unipotent radical volume
one. -/
def NormalizedParabolicConstantTermUnitStatement : Prop :=
  ∀ (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {n : ℕ} (B : BlockShape n)
    [MeasurableSpace (standardMaximalCompact E n)] [BorelSpace (standardMaximalCompact E n)]
    [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]
    (φ : SchwartzBruhat (GeneralLinear n E)),
    ⇑φ = (standardMaximalCompact E n : Set (GeneralLinear n E)).indicator 1 →
    ⇑(normalizedParabolicConstantTerm E B φ) =
      (leviIntegralCompacts E B : Set (B.Levi E)).indicator 1

/-- Proof of `NormalizedParabolicConstantTermUnitStatement` by
`normalizedParabolicConstantTerm_unit`. -/
theorem normalizedParabolicConstantTermUnit :
    NormalizedParabolicConstantTermUnitStatement.{u} := by
  intro E _ _ _ _ n B _ _ _ _ φ hφ
  exact normalizedParabolicConstantTerm_unit E B φ hφ

end Statement

end Langlands.BaseChange
