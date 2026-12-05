import Langlands.Representation.NormalizedIntertwining.WeylModulusMeasure
import Langlands.Representation.NormalizedIntertwining.WeylRadicalNormalization
import Langlands.Representation.NormalizedIntertwining.LeviMeasure
import Langlands.Representation.Plancherel.CovariantIwasawaExchange

/-! # Covariant exchange for Weyl inversion coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory Plancherel
open scoped ENNReal NNReal

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))

/-- The product of the square roots of the two Levi moduli on the shared Levi. -/
def weylPairingCoefficient (m : B.leviSubgroup F.Carrier) : ℝ≥0 :=
  NNReal.sqrt (T.leviModulus B ((B.leviEquiv F.Carrier).symm m) : ℝ≥0) *
    NNReal.sqrt (targetLeviModulus T B σ m : ℝ≥0)

/-- Exchange the forward and reverse inversion-coordinate integrals over the integral
maximal compact subgroup for a function with the indicated left covariance and
right open-subgroup invariance. The outer integrals use restricted ambient Haar. -/
theorem integral_exchange_weylCoordinates (Ψ : GeneralLinear n F.Carrier → ℂ) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel _
    letI : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
    ∀ (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
      (μG : Measure (GeneralLinear n F.Carrier)) [μG.IsHaarMeasure]
      (J : Subgroup (GeneralLinear n F.Carrier)), IsOpen (J : Set (GeneralLinear n F.Carrier)) →
      (∀ g : GeneralLinear n F.Carrier, ∀ j ∈ J, Ψ (g * j) = Ψ g) →
      (∀ (m : B.leviSubgroup F.Carrier) (g : GeneralLinear n F.Carrier),
        Ψ ((m : GeneralLinear n F.Carrier) * g) =
          ((weylPairingCoefficient T B σ m : ℝ) : ℂ) * Ψ g) →
      (∀ z g, Ψ (commonRadicalPoint B σ z * g) = Ψ g) →
      (∀ k ∈ maximalCompact T n, Integrable (fun x => Ψ (forwardRadicalPoint B σ x * k))
        (Measure.pi fun _ : InversionCoordinates B σ => μF)) →
      (∫ k in (maximalCompact T n : Set (GeneralLinear n F.Carrier)),
        ∫ x, Ψ (forwardRadicalPoint B σ x * k)
          ∂(Measure.pi fun _ : InversionCoordinates B σ => μF) ∂μG) =
      ∫ k in (maximalCompact T n : Set (GeneralLinear n F.Carrier)),
        ∫ y, Ψ (reverseRadicalPoint B σ y * k)
          ∂(Measure.pi fun _ : InversionCoordinates (permutedShape B σ) σ⁻¹ => μF) ∂μG := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.secondCountableTopology
  let := T.generalLinearSecondCountableTopology n
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearTopologicalGroup n
  let G := GeneralLinear n F.Carrier
  let : MeasurableSpace F.Carrier := borel _
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let (S : Subgroup G) : MeasurableSpace S := borel _
  let (S : Subgroup G) : BorelSpace S := ⟨rfl⟩
  intro μF _ μG _ J hJ hright hΨM hΨa hint
  let K := maximalCompact T n
  let M := B.leviSubgroup F.Carrier
  let U := B.unipotentSubgroup F.Carrier
  let U' := targetRadical F B σ
  let d := radicalNormalizationScale T B μF
  let μU := sourceRadicalMeasure B σ μF d
  let μU' := targetRadicalMeasure B σ μF d
  let μM := normalizedLeviMeasure T B
  let ν₀ := d • Measure.pi fun _ : CommonRadicalCoordinates B σ => μF
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μF
  let ν' := Measure.pi fun _ : InversionCoordinates (permutedShape B σ) σ⁻¹ => μF
  let χ (m : M) : ℝ≥0 := targetLeviModulus T B σ m
  let cV (m : M) : ℝ≥0 := forwardInversionModulus T B σ ((B.leviEquiv F.Carrier).symm m)
  let (S : Subgroup G) : SecondCountableTopology S :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace M := (B.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : LocallyCompactSpace U := (B.isClosed_unipotentSubgroup F.Carrier).locallyCompactSpace
  have hU'closed : IsClosed (U' : Set G) := by
    let w := weylRepresentative (F := F) B σ
    let e := MulAut.conj w⁻¹
    have he : Continuous (e.symm : G → G) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h := (permutedShape B σ).isClosed_unipotentSubgroup F.Carrier
    convert h.preimage he using 1
    ext g
    exact Subgroup.mem_map_equiv
  let : LocallyCompactSpace U' := hU'closed.locallyCompactSpace
  obtain ⟨hU, hU', hU'right, hUK, hU'K⟩ := normalizedRadicalMeasures_properties T B σ μF
  obtain ⟨hM, hMright, hMK⟩ := normalizedLeviMeasure_properties T B
  let : μU.IsHaarMeasure := hU
  let : μU'.IsHaarMeasure := hU'
  let : μU'.IsMulRightInvariant := hU'right
  let : μM.IsHaarMeasure := hM
  let : μM.IsMulRightInvariant := hMright
  have hO : IsOpen (T.Integers : Set F.Carrier) :=
    (LocalFieldData.ofInstances F.Carrier).isOpen_integers
  have hd : d ≠ ∞ := by
    apply ENNReal.inv_ne_top.mpr
    exact pow_ne_zero _ (hO.measure_pos μF ⟨0, T.Integers.zero_mem⟩).ne'
  let : IsFiniteMeasureOnCompacts ν₀ := IsFiniteMeasureOnCompacts.smul _ hd
  have hK : IsOpen (K : Set G) := BaseChange.TwistedVanDijk.isOpen_integralGL n
  have hKc : IsCompact (K : Set G) := BaseChange.TwistedVanDijk.isCompact_integralGL n
  have ha := measurable_commonRadicalPoint (F := F) B σ
  have hb := measurable_forwardRadicalPoint (F := F) B σ
  have hc := measurable_reverseRadicalPoint (F := F) B σ
  have hχ : Measurable fun m : M => (χ m : ℝ≥0∞) := by
    exact (ENNReal.continuous_coe.comp
      (Units.continuous_val.comp (continuous_targetLeviModulus T B σ))).measurable
  have hχmul (m m' : M) : χ (m * m') = χ m * χ m' :=
    congrArg Units.val ((targetLeviModulus T B σ).map_mul m m')
  have hχK (m : M) (hm : (m : G) ∈ K) : χ m = 1 :=
    congrArg Units.val (targetLeviModulus_eq_one_of_mem_maximalCompact T B σ m hm)
  have hcV (m : M) (f : G → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ y, f ((m : G)⁻¹ * forwardRadicalPoint B σ y * m) ∂ν =
        cV m * ∫⁻ y, f (forwardRadicalPoint B σ y) ∂ν := by
    have h := lintegral_forwardRadical_conj T B σ μF ((B.leviEquiv F.Carrier).symm m) f hf
    have hm : B.leviEmbedding F.Carrier ((B.leviEquiv F.Carrier).symm m) = (m : G) :=
      congrArg Subtype.val ((B.leviEquiv F.Carrier).apply_symm_apply m)
    rw [hm] at h
    exact h
  have hρ (m : M) : weylPairingCoefficient T B σ m * cV m = χ m :=
    halfModuli_mul_forwardInversionModulus T B σ ((B.leviEquiv F.Carrier).symm m)
  have hΨ : Measurable Ψ :=
    (LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant hJ Ψ hright).measurable
  exact CovariantIwasawaExchange.integral_exchange_covariant
    (μ := μG) (μM := μM) (μU := μU) (μU' := μU') (ν₀ := ν₀) (ν := ν) (ν' := ν')
    hK (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
    (exists_levi_mul_radical_mul_maximalCompact B T)
    (levi_mul_radical_mem_maximalCompact_iff B T) hUK
    (leviSubgroup_le_normalizer_targetRadical B σ)
    (exists_levi_mul_targetRadical_mul_maximalCompact B σ T)
    (levi_mul_targetRadical_mem_maximalCompact_iff B σ T) hU'K hMK ha hb hc
    (targetRadicalMeasure_map_common_mul_forward B σ μF d)
    (targetRadicalMeasure_map_forward_mul_common B σ μF d)
    (sourceRadicalMeasure_map_common_mul_reverse B σ μF d) χ cV (weylPairingCoefficient T B σ)
    hχ hχmul hχK (fun m f hf => lintegral_targetRadical_conj T B σ μF d m f hf) hcV hρ
    Ψ hΨ hΨM hΨa (CovariantIwasawaExchange.integrable_coordinates hb hJ hK hKc Ψ hright hint)

end Langlands.NormalizedIntertwining
