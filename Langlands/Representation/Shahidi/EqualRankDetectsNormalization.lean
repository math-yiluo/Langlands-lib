import Langlands.Representation.Shahidi.AdjacentSelfDualComparison

/-! # The self-dual diagonal comparison determines the adjacent measure -/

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

local notation "r" => n + 1
local notation "d" => (n + 1 + 1)
local notation "G" => GeneralLinear (n + 1 + 1) F.Carrier
local notation "q" => PadicField.TopologicalData.residueCardinality T
local notation "abv" => normalizedAbsoluteValue T
local notation "z" => Subtype.val (matrixUniformizer F (n + 1))

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : SelfDualHaar F.canonicalTopologicalData ψ)
local notation "D[" k "]" => equalRankExchangeUnipotentHaar F ν.val k
local notation "M[" k "]" => unipotentQuotientHaar F.Carrier k

/-- The diagonal comparison is required only on identical supercuspidals. -/
def SelfDualDiagonalComparison (m : ℕ) : Prop :=
  ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V),
    IsGeneric ψ m π → GeneralLinear.IsSupercuspidal π →
    ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (m + 1) π ω →
      IsRectangularLeviGammaComparison F ψ ν ν.val π π ω

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3500 in
/-- A nonzero value of the coefficient at one regular parameter forces
the uniform pairing scale to be the principal orbit mass ratio. -/
theorem kirillovNormalization_of_diagonalComparison (hψ : (T).additiveConductor ψ = 0)
    (hdiag : SelfDualDiagonalComparison.{uF, uV} F ψ ν r)
    (κ : ℝ) (hκ : HasUniformPrincipalOrbitMass F ν.val n M[r] M[n] κ) :
    UniformKirillovPairingNormalization.{uF, uV} F r ψ D[r] (κ.toNNReal • M[n]) := by
  let dn := equalRankExchangeUnipotentHaar F ν.val (n + 1)
  let dn₀ := equalRankExchangeUnipotentHaar F ν.val n
  let μ := unipotentQuotientHaar F.Carrier (n + 1)
  let μ₀ := unipotentQuotientHaar F.Carrier n
  have hμ := equalRankExchangeUnipotentHaar_compatible F ν.val (n + 1)
  have hμ₀ := equalRankExchangeUnipotentHaar_compatible F ν.val n
  let : μ₀.Regular := hμ₀.regular
  let : μ₀.IsOpenPosMeasure := hμ₀.isOpenPosMeasure
  obtain ⟨c, hc, hKir⟩ := exists_uniformKirillovPairingNormalization.{uF, uV} F r ψ dn μ₀
    hμ₀.right_invariant
  have hRow := (rowFourierCompatibility ψ ν.val d ν.property).2
  have hK (H : OpenSubgroup G) : ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ H := by
    obtain ⟨J, hJ, hJH⟩ :=
      (T).generalLinearCompactOpen d (H : Set G) (H.isOpen.mem_nhds H.one_mem)
    exact ⟨J, hJ, hJH⟩
  intro V _ _ π b ℓ hirr hsc hℓ hb
  have hπ : IsGeneric ψ r π := ⟨hirr, hsc.1, ℓ, hℓ⟩
  obtain ⟨ω, hω⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F π hsc.1 hirr
  obtain ⟨C, Γ, hC, hΓ, hCG⟩ := hdiag π hπ hsc ω hω
  have hpair := hKir V π b ℓ hirr hsc hℓ hb
  let L := hermitianDualWhittakerFunctional F r π ψ ℓ b hπ.2.1 hK
  have hEq : IsEqualRankGammaFactor q ψ abv ν.val π (smoothContragredient π) Γ := by
    simpa only [IsPadicSymmetricGammaFactor, le_refl, ite_true, IsPadicPairGammaFactor,
      IsPairGammaFactor, lt_irrefl, dite_false, dite_true] using hΓ
  obtain ⟨v, hv⟩ : ∃ v, ℓ.val v ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
  have hL : L.val ≠ 0 := by
    intro h
    have he := hermitianDualWhittakerFunctional_apply F r π ψ ℓ b hπ.2.1 hK v
    change L.val _ = _ at he
    rw [h, LinearMap.zero_apply] at he
    exact ((map_ne_zero (starRingEnd ℂ)).mpr hv) he.symm
  let := unipotentHaar_isMulRightInvariant F.Carrier (n + 1)
  have hFE := hEq.2.2.2 μ (unipotentQuotientHaar_isCompatible F.Carrier (n + 1)) ℓ L hℓ hL
  obtain ⟨A, hA⟩ := hC.2 ℓ.val ℓ.property ℓ.val ℓ.property hℓ hℓ
  let u := (ω (uniformizerUnit T) : ℂ) * (ω (uniformizerUnit T) : ℂ)⁻¹
  obtain ⟨B, hB⟩ := exists_halfPlane_norm_matrixRatio_lt_one abv z
    (matrixUniformizer_det_abs_lt_one F r) u 0
  let ε := (ω (-1) : ℂ) ^ d
  let S := ((fun t : ℝ => spectralPoint q (t : ℂ)) '' Set.Ioi (max A B)) \
    {x | Γ.denom.IsRoot x}
  have hS : S.Infinite := (infinite_spectralPoints_on_right (T).residueCardinality_gt_one _).sdiff
    (Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero Γ))
  obtain ⟨x, ⟨t, ht, rfl⟩, hreg⟩ := hS.nonempty
  have hA' : A < (t : ℂ).re := by rw [Complex.ofReal_re]; exact (le_max_left A B).trans_lt ht
  have ht' : B < (t : ℂ).re := by rw [Complex.ofReal_re]; exact (le_max_right A B).trans_lt ht
  obtain ⟨_, ⟨f, hf, _⟩, hAt⟩ := hA (t : ℂ) hA'
  have hΓreg : RationalEvaluation.RegularAt Γ (spectralPoint q (t : ℂ)) := hreg
  have he := equalRankStableCoefficient_mul_mass F n π π ν.val ψ (t : ℂ) hψ hRow dn dn₀
    μ μ₀ hμ hμ₀ κ hκ c hc ℓ ℓ hπ.2.1.1 hπ.2.1 hsc hirr hK b hb hpair hω hω Γ hFE v v hv hv
    (by simpa only [add_zero] using hB _ ht') hΓreg _ hAt
  have hε : RationalEvaluation.RegularAt (RatFunc.C ε) (spectralPoint q (t : ℂ)) := by
    simp [RationalEvaluation.RegularAt]
  have hval : RatFunc.eval (RingHom.id ℂ) (spectralPoint q (t : ℂ)) C =
      ε * RatFunc.eval (RingHom.id ℂ) (spectralPoint q (t : ℂ)) Γ := by
    rw [hCG, RatFunc.smul_eq_C_mul, RationalEvaluation.eval_mul hε hΓreg,
      RatFunc.eval_C, RingHom.id_apply]
  rw [← hval] at he
  have hr : κ / (c : ℝ) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    exact mul_right_cancel₀ (hAt f hf).1 (he.trans (one_mul _).symm)
  have hec := (div_eq_one_iff_eq (by exact_mod_cast hc.ne' : (c : ℝ) ≠ 0)).mp hr
  rwa [hec, Real.toNNReal_coe]

open RankinSelberg.DominantRankTransport

theorem exactAdjacentNormalization_of_diagonalComparison (hψ : (T).additiveConductor ψ = 0)
    (hdiag : SelfDualDiagonalComparison.{uF, uV} F (ψ.scale (-1)) (negatedSelfDualHaar F ψ ν) r) :
    HasExactAdjacentNormalization.{uF, uV} F r ψ ν.val := by
  obtain ⟨κ, hκ⟩ := exists_uniformPrincipalOrbitMass F ν.val n ψ D[r] D[n] M[r] M[n]
    (equalRankExchangeUnipotentHaar_compatible F ν.val r) (equalRankExchangeUnipotentHaar_compatible F ν.val n)
  have hp := (HighlyRamified.additiveConductor_scale_neg_one F ψ).trans hψ
  exact exactAdjacentNormalization_succ F n ψ ν.val hψ κ hκ
    (kirillovNormalization_of_diagonalComparison F n _ _ hp hdiag κ hκ)

end Langlands.Shahidi
