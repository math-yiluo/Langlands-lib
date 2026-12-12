import Langlands.Representation.Shahidi.ReflectedKirillovNormalization
import Langlands.Representation.Shahidi.ReflectedKirillovQuotient

/-! # A common smaller quotient measure for normalized supercuspidal pairings -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "P" => mirabolic n F.Carrier
local notation "U" => upperUnipotent n F.Carrier
local notation "N" => Mirabolic.upperUnipotent n F.Carrier
local notation "M" => LeftQuotient (Mirabolic.upperUnipotent n F.Carrier)
local notation "Q" => KirillovQuotient n F.Carrier

variable [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
  [MeasurableSpace (KirillovQuotient n F.Carrier)] [BorelSpace (KirillovQuotient n F.Carrier)]

/-- A fixed smaller quotient measure normalizes the Kirillov pairing for
all the supercuspidal blocks normalized with the specified unipotent measure. -/
def UniformKirillovPairingNormalization (ψ : UnitaryAdditiveCharacter F.Carrier)
    (dn : Measure (upperUnipotent (n + 1) F.Carrier)) (ν : Measure Q) : Prop :=
  ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (b : InvariantPositiveForm π) (ℓ : glFunctionals ψ n π),
      π.IsIrreducible → IsSupercuspidal π → ℓ.val ≠ 0 →
      IsWhittakerPairingNormalized ψ n π b ℓ dn → IsKirillovPairingNormalized ψ n π ℓ b ν

omit [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
  [MeasurableSpace (KirillovQuotient n F.Carrier)] [BorelSpace (KirillovQuotient n F.Carrier)] in
private theorem reflectedKirillovQuotient_rightTranslate (a : P) (x : M) :
    reflectedKirillovQuotient n (rightTranslate N a x) =
      rightTranslate U (quotientReflection n F.Carrier (Mirabolic.projection a))
        (reflectedKirillovQuotient n x) := by
  unfold reflectedKirillovQuotient
  rw [Homeomorph.trans_apply, MirabolicQuotient.quotientHomeomorph_rightTranslate,
    quotientReflectionHomeomorph_rightTranslate]
  rfl

set_option maxHeartbeats 3700000 in
/-- One positive rescaling of the reference quotient measure works for
all supercuspidal representations and normalized forms in the chosen universe. -/
theorem exists_uniformKirillovPairingNormalization
    (ψ : UnitaryAdditiveCharacter F.Carrier) (dn : Measure (upperUnipotent (n + 1) F.Carrier))
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (hν : ∀ a : GeneralLinear n F.Carrier, MeasurePreserving (rightTranslate U a) ν ν) :
    ∃ c : NNReal, 0 < c ∧ UniformKirillovPairingNormalization.{uF, uV} F n ψ dn (c • ν) := by
  classical
  let Ref : Prop := ∃ (V : Type uV) (ag : AddCommGroup V) (m : Module ℂ V),
    letI := ag
    letI := m
    ∃ (π : Representation ℂ G V) (b : InvariantPositiveForm π) (ℓ : glFunctionals ψ n π),
      π.IsIrreducible ∧ IsSupercuspidal π ∧ ℓ.val ≠ 0 ∧ IsWhittakerPairingNormalized ψ n π b ℓ dn
  by_cases hRef : Ref
  · obtain ⟨V, ag, m, π, b, ℓ, hirr, hπ, hℓ, hb⟩ := hRef
    let := ag
    let := m
    let : MeasurableSpace M := borel _
    have : BorelSpace M := ⟨rfl⟩
    have : T2Space M := leftQuotient_t2Space N Mirabolic.upperUnipotent_isClosed
    let e : M ≃ₜ Q := reflectedKirillovQuotient n
    let μ := Measure.map e.symm ν
    have hmap : Measure.map e μ = ν := by
      change Measure.map e (Measure.map e.symm ν) = ν
      rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
      simp only [Homeomorph.self_comp_symm, Measure.map_id]
    have : IsFiniteMeasureOnCompacts μ := by
      constructor
      intro K hK
      change Measure.map e.symm ν K < ⊤
      rw [Measure.map_apply e.symm.continuous.measurable hK.measurableSet]
      exact (e.symm.isCompact_preimage.mpr hK).measure_lt_top
    have : μ.IsOpenPosMeasure := by
      constructor
      intro S hS hS₀
      change Measure.map e.symm ν S ≠ 0
      rw [Measure.map_apply e.symm.continuous.measurable hS.measurableSet]
      exact (hS.preimage e.symm.continuous).measure_pos ν (hS₀.preimage e.symm.surjective) |>.ne'
    have hμ (a : P) : MeasurePreserving (rightTranslate N a) μ μ := by
      let a' := quotientReflection n F.Carrier (Mirabolic.projection a)
      have hA := hν a'
      have hcomp : rightTranslate N a ∘ e.symm = e.symm ∘ rightTranslate U a' := by
        funext x
        apply e.injective
        change e (rightTranslate N a (e.symm x)) = e (e.symm (rightTranslate U a' x))
        rw [e.apply_symm_apply, reflectedKirillovQuotient_rightTranslate F n]
        exact congrArg (rightTranslate U a') (e.apply_symm_apply x)
      have hm := (rightTranslate N a).continuous.measurable
      refine ⟨hm, ?_⟩
      change Measure.map (rightTranslate N a) (Measure.map e.symm ν) = Measure.map e.symm ν
      rw [Measure.map_map hm e.symm.continuous.measurable, hcomp,
        ← Measure.map_map e.symm.continuous.measurable hA.measurable, hA.map_eq]
    obtain ⟨c, hc, hpair⟩ := exists_kirillovPairingNormalized_smul F n π ψ ℓ hℓ hπ hirr μ hμ b
    rw [hmap] at hpair
    refine ⟨c, hc, ?_⟩
    intro W _ _ σ b' ℓ' hirr' hσ hℓ' hb'
    exact reflectedKirillovComparison_normalized F n π σ ψ ℓ ℓ' hℓ hℓ' hπ hσ hirr hirr'
      dn b b' hb hb' (c • ν) hpair
  · refine ⟨1, zero_lt_one, ?_⟩
    intro V ag m π b ℓ hirr hπ hℓ hb
    exact False.elim (hRef ⟨V, ag, m, π, b, ℓ, hirr, hπ, hℓ, hb⟩)

end Langlands.Shahidi
