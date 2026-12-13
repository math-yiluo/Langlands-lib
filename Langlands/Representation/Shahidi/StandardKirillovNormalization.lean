import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar
import Langlands.Representation.Shahidi.UniformKirillovQuotient
import Langlands.Representation.Unitary.Restriction

/-! # The uniform Kirillov pairing in the standard mirabolic -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration Whittaker
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance glTopologicalGroup : IsTopologicalGroup (GeneralLinear (n + 1) F.Carrier) :=
  (T).generalLinearTopologicalGroup (n + 1)

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₀" => GeneralLinear n F.Carrier
local notation "N" => upperUnipotent (n + 1) F.Carrier
local notation "U" => upperUnipotent n F.Carrier
local notation "Q" => KirillovQuotient n F.Carrier
local notation "θ" => quotientReflection (n + 1) F.Carrier
local notation "θ₀" => quotientReflection n F.Carrier
local notation "e" => quotientReflectionHomeomorph n F.Carrier

/-- The upper-left inclusion of the smaller group into the ordinary mirabolic. -/
abbrev standardKirillovInclusion : G₀ →* G := Bruhat.insert (Fin.last n)

theorem standardKirillovInclusion_eq_mirabolicLevi (g : G₀) :
    standardKirillovInclusion F n g = (Mirabolic.levi g).val := by
  apply Units.ext
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [Mirabolic.levi_bottom, ite_eq_left rfl, Bruhat.insert_p_p]
  · rename_i j
    rw [Mirabolic.levi_bottom, ite_eq_right (Fin.castSucc_ne_last j)]
    simpa only [Fin.succAbove_last] using Bruhat.insert_p_succAbove (Fin.last n) g j
  · rename_i i
    rw [Mirabolic.levi_last]
    simpa only [Fin.succAbove_last] using Bruhat.insert_succAbove_p (Fin.last n) g i
  · rename_i i j
    rw [Mirabolic.levi_first]
    simpa only [Fin.succAbove_last] using Bruhat.insert_succAbove_succAbove (Fin.last n) g i j

theorem quotientReflection_standardKirillovInclusion (g : G₀) :
    θ (standardKirillovInclusion F n g) = kirillovInclusion n (θ₀ g) := by
  rw [quotientReflection_apply, ← quotientReflection_insert]

/-- Supercuspidality is preserved by the reflection identifying the two
mirabolic realizations. -/
theorem isSupercuspidal_quotientReflection {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hπ : IsSupercuspidal π) :
    IsSupercuspidal (π.comp (θ).toMonoidHom) := by
  let E := innerPullbackEquiv π (weylLong (n + 1) F.Carrier)
  have hE : Representation.Equiv (π.comp (inverseTranspose (n + 1) F.Carrier).toMonoidHom)
      (π.comp (θ).toMonoidHom) := by
    refine Representation.Equiv.mk E.symm.toLinearEquiv ?_
    intro g
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun (E.symm.isIntertwining' (inverseTranspose (n + 1) F.Carrier g)) v
    change E.symm (π (inverseTranspose (n + 1) F.Carrier g) v) =
      π ((weylLong (n + 1) F.Carrier)⁻¹ * inverseTranspose (n + 1) F.Carrier g *
        weylLong (n + 1) F.Carrier) (E.symm v) at hv
    rw [weylLong_inv] at hv
    change E.symm (π (inverseTranspose (n + 1) F.Carrier g) v) = π (θ g) (E.symm v)
    rwa [quotientReflection_apply]
  exact isSupercuspidal_of_equiv hE (isSupercuspidal_comp_inverseTranspose π hπ)

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ n π)

set_option quotPrecheck false in
local notation "Π" => MonoidHom.comp π ((θ).toMonoidHom)
local notation "Ψ" => UnitaryAdditiveCharacter.scale ψ (-1)
local notation "L" => reflectedWhittakerFunctional F n π ψ ℓ

/-- The product of Whittaker coefficients on the smaller quotient, using the
upper-left inclusion in the last-row mirabolic. -/
def standardKirillovPairingIntegrand (v w : V) : Q → ℂ :=
  kirillovPairingIntegrand _ _ _ (reflectedWhittakerFunctional F n π ψ ℓ) v w ∘ e

@[simp] theorem standardKirillovPairingIntegrand_mk (v w : V) (g : G₀) :
    standardKirillovPairingIntegrand F n π ψ ℓ v w (Quotient.mk _ g) =
      ℓ.val (π (standardKirillovInclusion F n g) v) *
        starRingEnd ℂ (ℓ.val (π (standardKirillovInclusion F n g) w)) := by
  rw [standardKirillovPairingIntegrand, Function.comp_apply, quotientReflectionHomeomorph_mk,
    kirillovPairingIntegrand_mk]
  change ℓ.val (π (θ (kirillovInclusion n (θ₀ g))) v) *
    starRingEnd ℂ (ℓ.val (π (θ (kirillovInclusion n (θ₀ g))) w)) = _
  rw [← quotientReflection_standardKirillovInclusion F n g, quotientReflection_involutive]

variable [MeasurableSpace (KirillovQuotient n F.Carrier)] [BorelSpace (KirillovQuotient n F.Carrier)]

/-- The standard mirabolic pairing with a prescribed smaller quotient measure. -/
def IsStandardKirillovPairingNormalized (b : InvariantPositiveForm π) (ν : Measure Q) : Prop :=
  ∀ v w : V, Integrable (standardKirillovPairingIntegrand F n π ψ ℓ v w) ν ∧
    (∫ x, standardKirillovPairingIntegrand F n π ψ ℓ v w x ∂ν) = b.inner w v

theorem isStandardKirillovPairingNormalized_iff (b : InvariantPositiveForm π) (ν : Measure Q) :
    IsStandardKirillovPairingNormalized F n π ψ ℓ b ν ↔
      IsKirillovPairingNormalized _ _ _ L (b.comp (θ).toMonoidHom) (Measure.map e ν) := by
  unfold IsStandardKirillovPairingNormalized IsKirillovPairingNormalized standardKirillovPairingIntegrand
  simp only [(e).measurableEmbedding.integrable_map_iff, (e).measurableEmbedding.integral_map,
    Function.comp_def, InvariantPositiveForm.comp_inner]

variable [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
  [BorelSpace (upperUnipotent (n + 1) F.Carrier)]

omit [MeasurableSpace (KirillovQuotient n F.Carrier)] [BorelSpace (KirillovQuotient n F.Carrier)] in
private theorem whittakerPairingNormalized_reflect (b : InvariantPositiveForm π) (dn : Measure N)
    (h : IsWhittakerPairingNormalized ψ n π b ℓ dn) :
    IsWhittakerPairingNormalized _ _ _ (b.comp (θ).toMonoidHom) L
      (Measure.map (RankinSelberg.reflectedUnipotentEquiv n) dn) := by
  let E := (RankinSelberg.reflectedUnipotentEquiv (K := F.Carrier) n).toHomeomorph
  intro v w
  have he : whittakerPairingIntegrand Ψ n Π (b.comp (θ).toMonoidHom) v w ∘ E =
      whittakerPairingIntegrand ψ n π b v w := by
    funext u
    change b.inner (π (θ (reflectedUnipotent u).val) w) v *
      (standardCharacter Ψ n (reflectedUnipotent u) : ℂ) = _
    have hu : (reflectedUnipotent u).val = θ u.val := (quotientReflection_apply _ _ _).symm
    rw [RankinSelberg.standardCharacter_scale_neg_one, inverseStandardCharacter_reflected,
      hu, quotientReflection_involutive]
    rfl
  refine ⟨E.measurableEmbedding.integrable_map_iff.mpr ?_, ?_⟩
  · rw [he]
    exact h.integrable v w
  · change (∫ x, whittakerPairingIntegrand Ψ n Π (b.comp (θ).toMonoidHom) v w x ∂Measure.map E dn) = _
    rw [E.measurableEmbedding.integral_map]
    exact (congrArg (fun f : N → ℂ => ∫ x, f x ∂dn) he).trans (h v w).2

/-- A common standard-mirabolic measure for all the normalized forms at this rank. -/
def UniformStandardKirillovPairingNormalization (dn : Measure N) (ν : Measure Q) : Prop :=
  ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (b : InvariantPositiveForm π) (ℓ : glFunctionals ψ n π),
      π.IsIrreducible → IsSupercuspidal π → ℓ.val ≠ 0 →
      IsWhittakerPairingNormalized ψ n π b ℓ dn →
      IsStandardKirillovPairingNormalized F n π ψ ℓ b ν

set_option maxHeartbeats 4400000 in
/-- Transporting the uniform reflected normalization gives one positive scalar
for the standard mirabolic and the original Whittaker character. -/
theorem exists_uniformStandardKirillovPairingNormalization (dn : Measure N)
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (hν : ∀ a : G₀, MeasurePreserving (rightTranslate U a) ν ν) :
    ∃ c : NNReal, 0 < c ∧ UniformStandardKirillovPairingNormalization.{uF, uV} F n ψ dn (c • ν) := by
  let ν' := Measure.map e ν
  let dn' := Measure.map (RankinSelberg.reflectedUnipotentEquiv n) dn
  let : T2Space Q := leftQuotient_t2Space U (UpperUnipotent.isClosed (n := n) (R := F.Carrier))
  have : IsFiniteMeasureOnCompacts ν' := by
    constructor
    intro K hK
    rw [show ν' = Measure.map e ν from rfl, Measure.map_apply (e).continuous.measurable hK.measurableSet]
    exact ((e).isCompact_preimage.mpr hK).measure_lt_top
  have : ν'.IsOpenPosMeasure := by
    constructor
    intro S hS hS₀
    rw [show ν' = Measure.map e ν from rfl, Measure.map_apply (e).continuous.measurable hS.measurableSet]
    exact ((hS.preimage (e).continuous).measure_pos ν (hS₀.preimage (e).surjective)).ne'
  have hν' (a : G₀) : MeasurePreserving (rightTranslate U a) ν' ν' := by
    have hcomp : rightTranslate U a ∘ e = e ∘ rightTranslate U (θ₀ a) := by
      funext x
      simp only [Function.comp_apply, quotientReflectionHomeomorph_rightTranslate,
        quotientReflection_involutive]
    have hm := (rightTranslate U a).continuous.measurable
    refine ⟨hm, ?_⟩
    change Measure.map (rightTranslate U a) (Measure.map e ν) = Measure.map e ν
    rw [Measure.map_map hm (e).continuous.measurable, hcomp,
      ← Measure.map_map (e).continuous.measurable (hν (θ₀ a)).measurable, (hν (θ₀ a)).map_eq]
  obtain ⟨c, hc, h⟩ := exists_uniformKirillovPairingNormalization.{uF, uV} F n Ψ dn' ν' hν'
  refine ⟨c, hc, ?_⟩
  intro W _ _ σ b ℓ hirr hσ hℓ hb
  have hirr' := (isIrreducible_comp_continuousMulEquiv_iff σ
    (quotientReflectionContinuous (n + 1) F.Carrier)).mpr hirr
  have hpair := h W (σ.comp (θ).toMonoidHom) (b.comp (θ).toMonoidHom)
    (reflectedWhittakerFunctional F n σ ψ ℓ) hirr'
    (isSupercuspidal_quotientReflection F n σ hσ) hℓ (whittakerPairingNormalized_reflect F n σ ψ ℓ b dn hb)
  apply (isStandardKirillovPairingNormalized_iff F n σ ψ ℓ b _).mpr
  rwa [Measure.map_smul]
  exact (e).continuous.measurable.aemeasurable

end Langlands.Shahidi
