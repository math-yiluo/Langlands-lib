import Langlands.Representation.Classification.SpehPairIrreducible
import Langlands.Representation.Classification.MultisegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.Classification.SegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.Classification.CuspidalScalarNorm

/-!
# Speh representations twisted by complex determinant powers

Twisting a Langlands head of the Speh multisegment of a segment `Δ` with center `c` by
`|det|^z`, `z ∈ ℂ`, gives a Langlands head of the Speh multisegment of the twisted segment,
whose center is `c + Re z`.
-/

noncomputable section

namespace Langlands.Classification.SpehPair

open GeneralLinear PadicField.TopologicalData SegmentCenter

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

variable (T) in
/-- The character `|·|^z` of `F^×`; composed with the determinant it is `|det|^z`. -/
def complexPowerUnits (z : ℂ) : F.Carrierˣ →* ℂˣ :=
  T.unramifiedCharacter
    (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos z)

theorem isOpen_ker_complexPowerUnits (z : ℂ) :
    letI := T.topology
    IsOpen ((complexPowerUnits T z).ker : Set F.Carrierˣ) :=
  T.isOpen_ker_unramifiedCharacter _

theorem complexPowerUnits_comp_determinant (n : ℕ) (z : ℂ) :
    (complexPowerUnits T z).comp (determinant : GeneralLinear n F.Carrier →* F.Carrierˣ) =
      T.determinantComplexPower n z := rfl

/-- `|det g|^z` and `|det g|^(Re z)` have the same norm. -/
theorem norm_determinantComplexPower (n : ℕ) (z : ℂ) (g : GeneralLinear n F.Carrier) :
    ‖(T.determinantComplexPower n z g : ℂ)‖ = ‖(T.determinantPowerCharacter n z.re g : ℂ)‖ := by
  rw [T.determinantComplexPower_apply, coe_realPowerCharacter]
  have hpos : (0 : ℝ) < ((T.determinantNorm n g : NNReal) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (T.determinantNorm n g).ne_zero)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]

set_option maxHeartbeats 800000 in
/-- The scalar-uniformizer norm of the twist by `|det|^z` is that of the real twist by
`Re z`. -/
theorem scalarUniformizerNorm_characterTwist (ρ : T.CuspidalDatum.{uV, uF}) (z : ℂ) :
    (cuspidalCharacterTwist (complexPowerUnits T z) (isOpen_ker_complexPowerUnits z)
      ρ).scalarUniformizerNorm = (ρ.twist z.re).scalarUniformizerNorm := by
  let := T.topology
  let A := ρ.representative
  let χd := (complexPowerUnits T z).comp
    (determinant : GeneralLinear ρ.rank F.Carrier →* F.Carrierˣ)
  have hd : IsOpen (χd.ker : Set (GeneralLinear ρ.rank F.Carrier)) :=
    T.isOpen_ker_determinantComplexPower ρ.rank z
  let At := SupercuspidalRep.twist χd hd (ker_determinant_le_ker_comp _) A
  have hAt : (cuspidalCharacterTwist (complexPowerUnits T z) (isOpen_ker_complexPowerUnits z)
      ρ).IsRepresentedBy At := by
    change At.isoClass = SupercuspidalClass.twist _ _ _ ρ.cls
    rw [← ρ.isRepresentedBy_representative]
    rfl
  have hω := CuspidalDatum.scalarCharacter_eq_of_isRepresentedBy
    (cuspidalCharacterTwist (complexPowerUnits T z) (isOpen_ker_complexPowerUnits z) ρ) At hAt
    (ρ.scalarCharacter * χd.comp GeneralLinear.scalar)
    (hasScalarCharacter_twist _ ρ.scalarCharacter_acts)
  rw [CuspidalDatum.scalarUniformizerNorm_twist]
  unfold CuspidalDatum.scalarUniformizerNorm
  rw [hω]
  simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply, norm_mul]
  rw [show (χd (scalar (LocalFactor.PadicAbelian.uniformizerUnit T)) : ℂ) =
      (T.determinantComplexPower ρ.rank z
        (scalar (LocalFactor.PadicAbelian.uniformizerUnit T)) : ℂ) from rfl,
    norm_determinantComplexPower, IntegralTwistFreeness.scalar_uniformizer_value]
  have hq : (0 : ℝ) < T.residueCardinality :=
    lt_trans zero_lt_one (by exact_mod_cast T.residueCardinality_gt_one)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq _)]

theorem segmentCharacterTwist_twist (χ : F.Carrierˣ →* ℂˣ)
    (hχ : letI := T.topology; IsOpen (χ.ker : Set F.Carrierˣ)) (x : ℝ)
    (Δ : T.Segment.{uV, uF}) :
    segmentCharacterTwist χ hχ (Δ.twist x) = (segmentCharacterTwist χ hχ Δ).twist x := by
  simp only [segmentCharacterTwist, Segment.twist, cuspidalCharacterTwist_twist]

theorem spehSegmentMultisegment_characterTwist (χ : F.Carrierˣ →* ℂˣ)
    (hχ : letI := T.topology; IsOpen (χ.ker : Set F.Carrierˣ))
    (Δ : T.Segment.{uV, uF}) (k : ℕ) :
    (spehSegmentMultisegment Δ k).map (segmentCharacterTwist χ hχ) =
      spehSegmentMultisegment (segmentCharacterTwist χ hχ Δ) k := by
  unfold spehSegmentMultisegment
  simp only [Multiset.map_coe, List.map_ofFn]
  apply congrArg (fun f : Fin k → T.Segment.{uV, uF} =>
    (List.ofFn f : Multiset (T.Segment.{uV, uF})))
  funext i
  exact segmentCharacterTwist_twist χ hχ _ Δ

/-- Twisting by `|det|^z` moves the center by `Re z`. -/
theorem HasCenter.characterTwist {Δ : T.Segment.{uV, uF}} {c : ℝ} (hc : HasCenter Δ c)
    (z : ℂ) :
    HasCenter (segmentCharacterTwist (complexPowerUnits T z) (isOpen_ker_complexPowerUnits z)
      Δ) (c + z.re) := by
  unfold HasCenter at hc ⊢
  change ((cuspidalCharacterTwist (complexPowerUnits T z) (isOpen_ker_complexPowerUnits z)
    Δ.base).twist (((Δ.length : ℝ) - 1) / 2 - (c + z.re))).scalarUniformizerNorm = 1
  rw [← cuspidalCharacterTwist_twist, scalarUniformizerNorm_characterTwist,
    CuspidalDatum.twist_twist]
  have h : z.re + (((Δ.length : ℝ) - 1) / 2 - (c + z.re)) = ((Δ.length : ℝ) - 1) / 2 - c := by
    ring
  rw [h]
  exact hc

/-- The twist by `|det|^z` of a Langlands head of the Speh multisegment of a segment with
center `c` is a Langlands head of the Speh multisegment of a segment with center
`c + Re z`. -/
theorem exists_complexTwist_spehHead (z : ℂ) {Δ : T.Segment.{max uF uV, uF}}
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)}
    (hγ : T.IsSegmentHead Δ γ) {c : ℝ} (hc : HasCenter Δ c) {k n : ℕ}
    {S : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hS : (spehSegmentMultisegment Δ k).IsLanglandsHead S) :
    letI := T.topology
    ∃ (Δ' : T.Segment.{max uF uV, uF})
      (γ' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ'.degree F.Carrier)),
      T.IsSegmentHead Δ' γ' ∧ HasCenter Δ' (c + z.re) ∧
      (spehSegmentMultisegment Δ' k).IsLanglandsHead
        (S.twist (T.determinantComplexPower n z) (T.isOpen_ker_determinantComplexPower n z)) := by
  let := T.topology
  let χ := complexPowerUnits T z
  have hχ := isOpen_ker_complexPowerUnits (T := T) z
  have hr : IsOpen ((χ.comp (determinant : GeneralLinear Δ.rank F.Carrier →* F.Carrierˣ)).ker :
      Set (GeneralLinear Δ.rank F.Carrier)) := T.isOpen_ker_determinantComplexPower Δ.rank z
  have hd : IsOpen ((χ.comp (determinant : GeneralLinear Δ.degree F.Carrier →* F.Carrierˣ)).ker :
      Set (GeneralLinear Δ.degree F.Carrier)) := T.isOpen_ker_determinantComplexPower Δ.degree z
  refine ⟨segmentCharacterTwist χ hχ Δ, γ.twist (χ.comp determinant) hd, ?_,
    HasCenter.characterTwist hc z, ?_⟩
  · exact (segmentConstituentCharacterTwistCompatibility.{uF, max uF uV} F T Δ χ hr hd
      γ).2.1.mp hγ
  · have h := (characterTwist_forward χ hχ n (spehSegmentMultisegment Δ k) S
      (S.twist (T.determinantComplexPower n z) (T.isOpen_ker_determinantComplexPower n z))
      (Representation.Equiv.refl _)).2 hS
    rwa [spehSegmentMultisegment_characterTwist] at h

end Langlands.Classification.SpehPair
