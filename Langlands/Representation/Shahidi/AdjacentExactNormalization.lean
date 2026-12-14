import Langlands.Representation.Shahidi.AdjacentNormalization
import Langlands.Representation.Shahidi.AdjacentQuotientGamma

/-! # Exact adjacent normalization and the rank-one base case -/
noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis
open LocalFactor.PadicAbelian MeasureTheory QuotientIntegration RankinSelberg Whittaker
open scoped NNReal _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "G[" d "]" => GeneralLinear d F.Carrier
local notation "U[" d "]" => upperUnipotent d F.Carrier
local notation "Q[" d "]" => LeftQuotient (upperUnipotent d F.Carrier)
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
local notation "D[" d "]" => equalRankExchangeUnipotentHaar F μ d
local notation "M[" d "]" => unipotentQuotientHaar F.Carrier d

/-- The uniform Kirillov measure can be chosen with forward factor one. -/
def HasExactAdjacentNormalization : Prop :=
  ∃ ν : Measure Q[n], AdjacentNormalization.{uF, uV} F n ψ μ ν 1

private theorem exactNormalization_of_pairing (ν : Measure Q[n]) [ν.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] (κ : ℝ) (hκ : HasAdjacentForwardFactor F n ψ μ M[n] ν κ)
    (h : UniformStandardKirillovPairingNormalization.{uF, uV} F n ψ D[n] (κ.toNNReal • ν)) :
    HasExactAdjacentNormalization.{uF, uV} F n ψ μ := by
  have hp := hκ.1
  let c := κ.toNNReal
  have hc : 0 < c := Real.toNNReal_pos.mpr hp
  let : NeZero c := ⟨hc.ne'⟩
  refine ⟨c • ν, ?_, by infer_instance, h, ?_⟩
  · constructor
    intro S hS hS₀
    rw [Measure.smul_apply, show c • ν S = (c : ENNReal) * ν S from rfl]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne') (hS.measure_pos ν hS₀).ne'
  · have hfac := hκ.smul F n ψ μ c hc
    rwa [show (c : ℝ) = κ from Real.coe_toNNReal _ hp.le, div_self hp.ne'] at hfac

/-- For the trivial predecessor quotient, the mass from the last-row test
is precisely the reciprocal total mass of the rank-one unipotent. -/
theorem exactAdjacentNormalization_zero : HasExactAdjacentNormalization.{uF, uV} F 0 ψ μ := by
  let x : Q[0] := Quotient.mk _ (1 : G[0])
  let ν := Measure.dirac x
  let : ν.IsOpenPosMeasure := by
    constructor
    rintro S hS ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    rw [Subsingleton.elim g 1] at hy
    rw [show ν = Measure.dirac x from rfl, Measure.dirac_apply_of_mem hy]
    exact one_ne_zero
  let d := (D[0]).real Set.univ
  have hf := hasAdjacentForwardFactor_zero F ψ μ ν (by simp [ν])
  have hd : 0 < d := inv_pos.mp hf.1
  apply exactNormalization_of_pairing F 0 ψ μ ν d⁻¹ hf
  intro V _ _ π b ℓ _ _ _ hb v w
  have h := (hb v w).2
  have he : whittakerPairingIntegrand ψ 0 π b v w = fun _ => b.inner w v := by
    funext u
    let : Subsingleton (upperUnipotent (0 + 1) F.Carrier) := subsingleton_upperUnipotent_one
    rw [Subsingleton.elim u 1]
    simp [whittakerPairingIntegrand]
  rw [he, integral_const, Complex.real_smul] at h
  change (d : ℂ) * b.inner w v = _ at h
  have hi : Integrable (standardKirillovPairingIntegrand F 0 π ψ ℓ v w) ν := integrable_dirac (by simp)
  refine ⟨hi.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ (inv_pos.mpr hd).le, Complex.real_smul,
    Complex.ofReal_inv, show ν = Measure.dirac x from rfl, integral_dirac]
  unfold x
  rw [standardKirillovPairingIntegrand_mk, map_one, map_one, Module.End.one_apply,
    Module.End.one_apply, ← h, inv_mul_cancel_left₀ (by exact_mod_cast hd.ne')]

private theorem standardNormalization_of_reflected (ν : Measure Q[n])
    (hν : reflectedQuotientMeasure n F.Carrier ν = ν)
    (h : UniformKirillovPairingNormalization.{uF, uV} F n (ψ.scale (-1)) D[n] ν) :
    UniformStandardKirillovPairingNormalization.{uF, uV} F n ψ D[n] ν := by
  intro V _ _ π b ℓ hirr hsc hℓ hb
  let θ := quotientReflection (n + 1) F.Carrier
  let σ := π.comp θ.toMonoidHom
  let B := b.comp θ.toMonoidHom
  let L := reflectedWhittakerFunctional F n π ψ ℓ
  have hr : IsWhittakerPairingNormalized (ψ.scale (-1)) n σ B L D[n] := by
    let e := (reflectedUnipotentEquiv (K := F.Carrier) n).toHomeomorph
    have hm : Measure.map e D[n] = D[n] := (measurePreserving_reflectedUnipotent n D[n]).map_eq
    intro v w
    have he : whittakerPairingIntegrand (ψ.scale (-1)) n σ B v w ∘ e =
        whittakerPairingIntegrand ψ n π b v w := by
      funext u
      change b.inner (π (θ (reflectedUnipotent u).val) w) v *
        (standardCharacter (ψ.scale (-1)) n (reflectedUnipotent u) : ℂ) = _
      have hu : (reflectedUnipotent u).val = θ u.val := (quotientReflection_apply _ _ _).symm
      rw [RankinSelberg.standardCharacter_scale_neg_one, inverseStandardCharacter_reflected,
        hu, quotientReflection_involutive]
      rfl
    rw [← hm]
    refine ⟨e.measurableEmbedding.integrable_map_iff.mpr ?_, ?_⟩
    · rw [he]
      exact hb.integrable v w
    rw [e.measurableEmbedding.integral_map]
    exact (congrArg (fun f : U[n + 1] → ℂ => ∫ x, f x ∂D[n]) he).trans (hb v w).2
  have hirr' := (isIrreducible_comp_continuousMulEquiv_iff π
    (quotientReflectionContinuous (n + 1) F.Carrier)).mpr hirr
  apply (isStandardKirillovPairingNormalized_iff F n π ψ ℓ b ν).mpr
  unfold reflectedQuotientMeasure at hν
  rw [hν]
  exact h V σ B L hirr' (isSupercuspidal_quotientReflection F n π hsc) hℓ hr

/-- In positive predecessor rank the quotient factor is exactly one if the
reflected Kirillov measure uses the principal orbit mass ratio. -/
theorem exactAdjacentNormalization_succ (hψ : (T).additiveConductor ψ = 0)
    (κ : ℝ) (hκ : HasUniformPrincipalOrbitMass F μ n M[n + 1] M[n] κ)
    (h : UniformKirillovPairingNormalization.{uF, uV} F (n + 1) (ψ.scale (-1))
      D[n + 1] (κ.toNNReal • M[n])) :
    HasExactAdjacentNormalization.{uF, uV} F (n + 1) ψ μ := by
  have hν := equalRankExchangeUnipotentHaar_compatible F μ (n + 1)
  have hν₀ := equalRankExchangeUnipotentHaar_compatible F μ n
  let : (M[n]).Regular := hν₀.regular
  let : (M[n]).IsOpenPosMeasure := hν₀.isOpenPosMeasure
  refine exactNormalization_of_pairing F (n + 1) ψ μ M[n] κ
    (hasAdjacentForwardFactor_succ F n ψ μ hψ D[n + 1] D[n] M[n + 1] M[n] hν hν₀ κ hκ)
    (standardNormalization_of_reflected F (n + 1) ψ μ _ ?_ h)
  have he := reflectedQuotientMeasure_unipotentQuotientHaar F n
  unfold reflectedQuotientMeasure at he ⊢
  rw [Measure.map_smul, he]
  exact (quotientReflectionHomeomorph (n + 1) F.Carrier).continuous.measurable.aemeasurable

end Langlands.Shahidi
