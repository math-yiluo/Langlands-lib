import Langlands.Representation.Classification.CuspidalScalarNorm
import Langlands.Representation.Classification.MultisegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.Classification.SegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.Classification.SegmentHeadProductIrreducibilityProof
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableStrip

/-! # Linkage of the segments of two twisted square-integrable blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Classification CategoryTheory
open PadicField.TopologicalData

universe uF uV

/-- The arithmetic progression `{α, α + 1, …, α + m - 1}` of real numbers. -/
def realProgression (α : ℝ) (m : ℕ) : Set ℝ := {y | ∃ i : ℕ, i < m ∧ α + i = y}

theorem mem_realProgression {α y : ℝ} {m : ℕ} :
    y ∈ realProgression α m ↔ ∃ i : ℕ, i < m ∧ α + i = y := Iff.rfl

/-- Zelevinsky's linkage for two progressions of step one whose midpoints satisfy
`α + (m - 1)/2 < β + (m' - 1)/2`: they are linked exactly when `β - α` is an integer,
`α < β`, `α + m < β + m'` and `β ≤ α + m`. -/
theorem realProgression_linked_iff (α β : ℝ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hc : 2 * α + m < 2 * β + m') :
    (¬ realProgression α m ⊆ realProgression β m' ∧
        ¬ realProgression β m' ⊆ realProgression α m ∧
        ∃ γ : ℝ, ∃ k : ℕ, 0 < k ∧
          realProgression γ k = realProgression α m ∪ realProgression β m') ↔
      ((∃ z : ℤ, β - α = z) ∧ α < β ∧ α + m < β + m' ∧ β ≤ α + m) := by
  constructor
  · rintro ⟨hAB, hBA, γ, k, -, hγ⟩
    have hαU : α ∈ realProgression γ k := by
      rw [hγ]; exact Or.inl ⟨0, hm, by simp⟩
    have hβU : β ∈ realProgression γ k := by
      rw [hγ]; exact Or.inr ⟨0, hm', by simp⟩
    obtain ⟨i₁, hi₁, hα⟩ := hαU
    obtain ⟨i₂, hi₂, hβ⟩ := hβU
    have hz : β - α = ((i₂ : ℤ) - i₁ : ℤ) := by push_cast; linarith
    -- `α < β`
    have hlt : α < β := by
      by_contra hle
      push Not at hle
      apply hAB
      have hend : α + m ≤ β + m' := by
        by_contra hgt
        push Not at hgt
        linarith
      rintro y ⟨i, hi, rfl⟩
      have hd : (0 : ℤ) ≤ (i₁ : ℤ) - i₂ := by
        have h₁ : (i₂ : ℝ) ≤ i₁ := by linarith
        have h₂ : i₂ ≤ i₁ := by exact_mod_cast h₁
        omega
      refine ⟨((i₁ : ℤ) - i₂ + i).toNat, ?_, ?_⟩
      · have h1 : (((i₁ : ℤ) - i₂ + i).toNat : ℝ) = (i₁ : ℝ) - i₂ + i := by
          rw [show (((i₁ : ℤ) - i₂ + i).toNat : ℝ) = (((i₁ : ℤ) - i₂ + i).toNat : ℤ) by rfl,
            Int.toNat_of_nonneg (by omega)]
          push_cast; ring
        have hi' : (i : ℝ) < m := by exact_mod_cast hi
        have : (((i₁ : ℤ) - i₂ + i).toNat : ℝ) < m' := by rw [h1]; linarith
        exact_mod_cast this
      · have h1 : (((i₁ : ℤ) - i₂ + i).toNat : ℝ) = (i₁ : ℝ) - i₂ + i := by
          rw [show (((i₁ : ℤ) - i₂ + i).toNat : ℝ) = (((i₁ : ℤ) - i₂ + i).toNat : ℤ) by rfl,
            Int.toNat_of_nonneg (by omega)]
          push_cast; ring
        rw [h1]; linarith
    have hd : (0 : ℤ) < (i₂ : ℤ) - i₁ := by
      have h₁ : (i₁ : ℝ) < i₂ := by linarith
      have h₂ : i₁ < i₂ := by exact_mod_cast h₁
      omega
    -- `α + m < β + m'`
    have hend : α + m < β + m' := by
      by_contra hle
      push Not at hle
      apply hBA
      rintro y ⟨j, hj, rfl⟩
      refine ⟨i₂ - i₁ + j, ?_, ?_⟩
      · have hj' : (j : ℝ) < m' := by exact_mod_cast hj
        have hcast : ((i₂ - i₁ + j : ℕ) : ℝ) = (i₂ : ℝ) - i₁ + j := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
        have : ((i₂ - i₁ + j : ℕ) : ℝ) < m := by rw [hcast]; linarith
        exact_mod_cast this
      · have hcast : ((i₂ - i₁ + j : ℕ) : ℝ) = (i₂ : ℝ) - i₁ + j := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
        rw [hcast]; linarith
    -- `β ≤ α + m`
    have hgap : β ≤ α + m := by
      by_contra hgt
      push Not at hgt
      have hlast : β + ((m' - 1 : ℕ) : ℝ) ∈ realProgression γ k := by
        rw [hγ]; exact Or.inr ⟨m' - 1, by omega, rfl⟩
      obtain ⟨i₃, hi₃, h₃⟩ := hlast
      have hmid : α + m ∈ realProgression γ k := by
        refine ⟨i₁ + m, ?_, ?_⟩
        · have hle : (i₁ : ℝ) + m < i₃ := by
            have : (0 : ℝ) ≤ ((m' - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          have : ((i₁ + m : ℕ) : ℝ) < k := by
            push_cast
            have : (i₃ : ℝ) < k := by exact_mod_cast hi₃
            linarith
          exact_mod_cast this
        · push_cast; linarith
      rw [hγ] at hmid
      rcases hmid with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
      · have : (i : ℝ) = m := by linarith
        have : i = m := by exact_mod_cast this
        omega
      · have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
    exact ⟨⟨_, hz⟩, hlt, hend, hgap⟩
  · rintro ⟨⟨z, hz⟩, hlt, hend, hgap⟩
    have hzpos : 0 < z := by
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    set d : ℕ := z.toNat with hd
    have hdz : (d : ℝ) = z := by
      rw [hd, show ((z.toNat : ℕ) : ℝ) = ((z.toNat : ℤ) : ℝ) by rfl,
        Int.toNat_of_nonneg hzpos.le]
    have hβ : β = α + d := by rw [hdz]; linarith
    have hd1 : 1 ≤ d := by omega
    have hdm : d ≤ m := by
      have : (d : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hmd : m < d + m' := by
      have : (m : ℝ) < d + m' := by linarith
      exact_mod_cast this
    refine ⟨?_, ?_, α, d + m', by omega, ?_⟩
    · intro h
      obtain ⟨j, -, hj⟩ := h (show α ∈ realProgression α m from ⟨0, hm, by simp⟩)
      have : (d : ℝ) + j = 0 := by linarith
      have : d + j = 0 := by exact_mod_cast this
      omega
    · intro h
      obtain ⟨i, hi, hi'⟩ := h
        (show β + ((m' - 1 : ℕ) : ℝ) ∈ realProgression β m' from ⟨m' - 1, by omega, rfl⟩)
      have hcast : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have : (i : ℝ) = d + m' - 1 := by rw [hcast] at hi'; linarith
      have : (i : ℝ) + 1 = ((d + m' : ℕ) : ℝ) := by push_cast; linarith
      have : i + 1 = d + m' := by exact_mod_cast this
      omega
    · ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases him : i < m
        · exact Or.inl ⟨i, him, rfl⟩
        · refine Or.inr ⟨i - d, by omega, ?_⟩
          rw [hβ, Nat.cast_sub (by omega)]
          ring
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨i, by omega, rfl⟩
        · refine ⟨d + j, by omega, ?_⟩
          rw [hβ]; push_cast; ring

section Line

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Real twists of a cuspidal datum are pairwise distinct. -/
theorem cuspidalDatum_realTwist_injective (c : T.CuspidalDatum.{uV, uF}) :
    Function.Injective (fun u : ℝ => c.twist u) := fun _ _ h =>
  c.strictAnti_scalarUniformizerNorm_twist.injective
    (congrArg CuspidalDatum.scalarUniformizerNorm h)

/-- The support of a segment beginning at `ν^α c` is the image of `{α, …, α + m - 1}`. -/
theorem segment_support_eq_image (c : T.CuspidalDatum.{uV, uF}) (Δ : T.Segment.{uV, uF})
    {α : ℝ} (h : Δ.base = c.twist α) :
    Δ.support = (fun u : ℝ => c.twist u) '' realProgression α Δ.length := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨α + i, ⟨i, hi, rfl⟩, ?_⟩
    simp only [Segment.member, h, CuspidalDatum.twist_twist, add_comm]
  · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by simp only [Segment.member, h, CuspidalDatum.twist_twist, add_comm]⟩

/-- Linkage of two segments on the line `{ν^u c : u ∈ ℝ}` of a cuspidal datum `c`. -/
theorem segment_isLinked_iff_of_line (c : T.CuspidalDatum.{uV, uF})
    (Δ₁ Δ₂ : T.Segment.{uV, uF}) {α β : ℝ} (h₁ : Δ₁.base = c.twist α)
    (h₂ : Δ₂.base = c.twist β) (hc : 2 * α + Δ₁.length < 2 * β + Δ₂.length) :
    Δ₁.IsLinked Δ₂ ↔ ((∃ z : ℤ, β - α = z) ∧ α < β ∧ α + Δ₁.length < β + Δ₂.length ∧
      β ≤ α + Δ₁.length) := by
  rw [← realProgression_linked_iff α β Δ₁.length_pos Δ₂.length_pos hc]
  have hE : Function.Injective (fun u : ℝ => c.twist u) := cuspidalDatum_realTwist_injective c
  unfold Segment.IsLinked
  rw [segment_support_eq_image c Δ₁ h₁, segment_support_eq_image c Δ₂ h₂,
    Set.image_subset_image_iff hE, Set.image_subset_image_iff hE]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · rintro ⟨Ω, hΩ⟩
    have hb : Ω.base ∈ (fun u : ℝ => c.twist u) ''
        (realProgression α Δ₁.length ∪ realProgression β Δ₂.length) := by
      rw [Set.image_union, ← hΩ]
      exact Ω.base_mem_support
    obtain ⟨γ, -, hγ⟩ := hb
    refine ⟨γ, Ω.length, Ω.length_pos, ?_⟩
    apply Set.image_injective.mpr hE
    rw [← segment_support_eq_image c Ω hγ.symm, hΩ, Set.image_union]
  · rintro ⟨γ, k, hk, hγ⟩
    refine ⟨⟨c.twist γ, k, hk⟩, ?_⟩
    rw [segment_support_eq_image c ⟨c.twist γ, k, hk⟩ (α := γ) rfl, ← Set.image_union, ← hγ]

end Line

section ComplexTwist

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The character `a ↦ |a|^w` of `Fˣ`, for the normalized absolute value of `F`. -/
def complexPowerCharacter (w : ℂ) : F.Carrierˣ →* ℂˣ :=
  T.unramifiedCharacter
    (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos w)

theorem isOpen_ker_complexPowerCharacter (w : ℂ) :
    letI := T.topology
    IsOpen ((complexPowerCharacter T w).ker : Set F.Carrierˣ) :=
  T.isOpen_ker_unramifiedCharacter _

theorem complexPowerCharacter_comp_determinant (n : ℕ) (w : ℂ) :
    (complexPowerCharacter T w).comp
        (determinant : GeneralLinear n F.Carrier →* F.Carrierˣ) =
      T.determinantComplexPower n w :=
  rfl

/-- The twist `ν^w Δ = [ν^w ρ, ν^(w + m - 1) ρ]` of a segment by a complex power of `|det|`. -/
def complexTwistSegment (w : ℂ) (Δ : T.Segment.{uV, uF}) : T.Segment.{uV, uF} :=
  Classification.segmentCharacterTwist (complexPowerCharacter T w)
    (isOpen_ker_complexPowerCharacter T w) Δ

@[simp]
theorem complexTwistSegment_length (w : ℂ) (Δ : T.Segment.{uV, uF}) :
    (complexTwistSegment T w Δ).length = Δ.length := rfl

@[simp]
theorem complexTwistSegment_rank (w : ℂ) (Δ : T.Segment.{uV, uF}) :
    (complexTwistSegment T w Δ).rank = Δ.rank := rfl

/-- Twisting by `|det|^w` carries the head of `Δ` to the head of `ν^w Δ`. -/
theorem isSegmentHead_complexTwistSegment (Δ : T.Segment.{max uF uV, uF})
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (h : T.IsSegmentHead Δ π) (w : ℂ) :
    letI := T.topology
    T.IsSegmentHead (complexTwistSegment T w Δ)
      (SmoothRep.twist (T.determinantComplexPower Δ.degree w)
        (T.isOpen_ker_determinantComplexPower Δ.degree w) π) :=
  ((Classification.segmentConstituentCharacterTwistCompatibility.{uF, max uF uV} F T) Δ
    (complexPowerCharacter T w) (T.isOpen_ker_determinantComplexPower Δ.rank w)
    (T.isOpen_ker_determinantComplexPower Δ.degree w) π).2.1.mp h

end ComplexTwist

section CuspidalComplexTwist

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The twist `ν^w c` of a cuspidal datum by a complex power of `|det|`. -/
def cuspidalComplexTwist (w : ℂ) (c : T.CuspidalDatum.{uV, uF}) : T.CuspidalDatum.{uV, uF} :=
  Classification.cuspidalCharacterTwist (complexPowerCharacter T w)
    (isOpen_ker_complexPowerCharacter T w) c

theorem complexTwistSegment_base (w : ℂ) (Δ : T.Segment.{uV, uF}) :
    (complexTwistSegment T w Δ).base = cuspidalComplexTwist T w Δ.base := rfl

theorem cuspidalComplexTwist_twist (w : ℂ) (s : ℝ) (c : T.CuspidalDatum.{uV, uF}) :
    cuspidalComplexTwist T w (c.twist s) = (cuspidalComplexTwist T w c).twist s :=
  Classification.cuspidalCharacterTwist_twist _ _ s c

theorem cuspidalComplexTwist_add (w w' : ℂ) (c : T.CuspidalDatum.{uV, uF}) :
    cuspidalComplexTwist T w (cuspidalComplexTwist T w' c) =
      cuspidalComplexTwist T (w + w') c := by
  let := T.topology
  obtain ⟨r, hr, a⟩ := c
  have hmul : (complexPowerCharacter T w).comp
        (determinant : GeneralLinear r F.Carrier →* F.Carrierˣ) *
      (complexPowerCharacter T w').comp determinant = T.determinantComplexPower r (w + w') :=
    (T.determinantComplexPower_add r w w').symm
  have hopen : IsOpen (((complexPowerCharacter T w).comp
        (determinant : GeneralLinear r F.Carrier →* F.Carrierˣ) *
      (complexPowerCharacter T w').comp determinant).ker : Set (GeneralLinear r F.Carrier)) := by
    rw [hmul]
    exact T.isOpen_ker_determinantComplexPower r (w + w')
  apply congrArg (CuspidalDatum.mk r hr)
  exact (SupercuspidalClass.twist_twist _ _ _ _ hopen _ _ a).trans
    (SupercuspidalClass.twist_congr hmul _ _ _ _ a)

theorem cuspidalComplexTwist_ofReal (s : ℝ) (c : T.CuspidalDatum.{uV, uF}) :
    cuspidalComplexTwist T (s : ℂ) c = c.twist s := by
  let := T.topology
  obtain ⟨r, hr, a⟩ := c
  apply congrArg (CuspidalDatum.mk r hr)
  exact SupercuspidalClass.twist_congr (T.determinantComplexPower_ofReal r s) _ _ _ _ a

@[simp]
theorem cuspidalComplexTwist_zero (c : T.CuspidalDatum.{uV, uF}) :
    cuspidalComplexTwist T 0 c = c := by
  simpa using cuspidalComplexTwist_ofReal T 0 c

/-- The complex twist of a represented class is represented by the twisted representative. -/
theorem isRepresentedBy_cuspidalComplexTwist (c : T.CuspidalDatum.{uV, uF})
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := c.rank))
    (hA : c.IsRepresentedBy A) (w : ℂ) :
    letI := T.topology
    (cuspidalComplexTwist T w c).IsRepresentedBy
      (SupercuspidalRep.twist (T.determinantComplexPower c.rank w)
        (T.isOpen_ker_determinantComplexPower c.rank w)
        (ker_determinant_le_ker_comp (n := c.rank) (complexPowerCharacter T w)) A) := by
  let := T.topology
  exact congrArg (SupercuspidalClass.twist ((complexPowerCharacter T w).comp
    (determinant : GeneralLinear c.rank F.Carrier →* F.Carrierˣ))
    ((isOpen_ker_complexPowerCharacter T w).preimage (T.generalLinearDeterminant c.rank).continuous)
    (ker_determinant_le_ker_comp _)) hA

/-- `|det(ϖ · 1_r)| = q^(-r) < 1` for `r ≠ 0`. -/
theorem determinantNorm_scalar_uniformizer_lt_one {r : ℕ} (hr : r ≠ 0) :
    ((T.determinantNorm r (scalar (LocalFactor.PadicAbelian.uniformizerUnit T)) : NNReal) : ℝ)
      < 1 := by
  rw [T.determinantNorm_scalar]
  simp only [Units.val_pow_eq_pow_val, NNReal.coe_pow, T.normalizedAbsUnits_coe,
    LocalFactor.PadicAbelian.uniformizerUnit_coe, T.normalizedAbs_uniformizer, zpow_neg_one]
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  exact pow_lt_one₀ (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hq) hr

/-- For a class represented by a unitarizable supercuspidal representation, the
scalar-uniformizer norm of `ν^w c` is `|det(ϖ · 1_r)|^(Re w)`. -/
theorem scalarUniformizerNorm_cuspidalComplexTwist (c : T.CuspidalDatum.{max uF uV, uF})
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := c.rank))
    (hA : c.IsRepresentedBy A) (hu : letI := T.topology; IsUnitarizable A.obj.representation)
    (w : ℂ) :
    (cuspidalComplexTwist T w c).scalarUniformizerNorm =
      ((T.determinantNorm c.rank (scalar (LocalFactor.PadicAbelian.uniformizerUnit T)) :
        NNReal) : ℝ) ^ w.re := by
  let := T.topology
  let At := SupercuspidalRep.twist (T.determinantComplexPower c.rank w)
    (T.isOpen_ker_determinantComplexPower c.rank w)
    (ker_determinant_le_ker_comp (n := c.rank) (complexPowerCharacter T w)) A
  have hAt : (cuspidalComplexTwist T w c).IsRepresentedBy At :=
    isRepresentedBy_cuspidalComplexTwist T c A hA w
  obtain ⟨ω, hω⟩ := SegmentFullJacquet.exists_hasScalarCharacter F T At
  have heq := CuspidalDatum.scalarCharacter_eq_of_isRepresentedBy (cuspidalComplexTwist T w c) At hAt ω hω
  let u := unitaryExponentData_complexTwist T A.obj hu w
  let : At.obj.representation.IsIrreducible := At.property.1
  let : Nontrivial At.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear c.rank F.Carrier)) At.obj.representation.asModule
  have hnorm := unitaryExponentScalarNorm (GeneralLinear c.rank F.Carrier) At.obj
    (T.determinantNorm c.rank) At.obj.representation u
    (scalar (LocalFactor.PadicAbelian.uniformizerUnit T)) _
    (hω (LocalFactor.PadicAbelian.uniformizerUnit T))
  unfold CuspidalDatum.scalarUniformizerNorm
  rw [heq]
  exact hnorm

/-- If `ν^w c = c'` for classes represented by unitarizable supercuspidal
representations, then `Re w = 0`. -/
theorem re_eq_zero_of_cuspidalComplexTwist_eq (c c' : T.CuspidalDatum.{max uF uV, uF})
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := c.rank))
    (hA : c.IsRepresentedBy A) (hu : letI := T.topology; IsUnitarizable A.obj.representation)
    (A' : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := c'.rank))
    (hA' : c'.IsRepresentedBy A')
    (hu' : letI := T.topology; IsUnitarizable A'.obj.representation)
    {w : ℂ} (h : cuspidalComplexTwist T w c = c') : w.re = 0 := by
  have h1 := scalarUniformizerNorm_cuspidalComplexTwist T c A hA hu w
  have h2 := scalarUniformizerNorm_cuspidalComplexTwist T c' A' hA' hu' 0
  rw [cuspidalComplexTwist_zero, Complex.zero_re, Real.rpow_zero] at h2
  rw [h, h2] at h1
  set a := ((T.determinantNorm c.rank (scalar (LocalFactor.PadicAbelian.uniformizerUnit T)) :
    NNReal) : ℝ)
  have ha : a < 1 := determinantNorm_scalar_uniformizer_lt_one T c.rank_pos.ne'
  have ha0 : 0 < a := by
    exact_mod_cast (pos_iff_ne_zero.mpr (T.determinantNorm c.rank
      (scalar (LocalFactor.PadicAbelian.uniformizerUnit T))).ne_zero)
  rw [Real.rpow_def_of_pos ha0] at h1
  have h3 := Real.exp_eq_one_iff _ |>.mp h1.symm
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (Real.log_neg ha0 ha).ne
  · exact h4

/-- Two represented classes are equal exactly when their ranks agree and the
representatives are isomorphic. -/
theorem cuspidalDatum_eq_iff_of_isRepresentedBy (c c' : T.CuspidalDatum.{uV, uF})
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := c.rank))
    (hA : c.IsRepresentedBy A)
    (A' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := c'.rank))
    (hA' : c'.IsRepresentedBy A') :
    c = c' ↔ ∃ h : c'.rank = c.rank, letI := T.topology; Nonempty (A.obj ≅ h ▸ A'.obj) := by
  let := T.topology
  obtain ⟨r, hr, a⟩ := c
  obtain ⟨r', hr', a'⟩ := c'
  change A.isoClass = a at hA
  change A'.isoClass = a' at hA'
  constructor
  · intro h
    cases h
    refine ⟨rfl, ?_⟩
    obtain ⟨e⟩ := (SupercuspidalRep.isoClass_eq_iff A A').mp (hA.trans hA'.symm)
    exact ⟨(supercuspidalProperty (F := F.Carrier) (n := r)).ι.mapIso e⟩
  · rintro ⟨h, ⟨e⟩⟩
    change r' = r at h
    subst h
    have hAA : A.isoClass = A'.isoClass :=
      (SupercuspidalRep.isoClass_eq_iff A A').mpr ⟨SupercuspidalRep.isoMk e⟩
    rw [← hA, ← hA', hAA]

end CuspidalComplexTwist

section PairLinkage

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The beginnings of two linked segments lie on a common line: `b(Δ₂) = ν^z b(Δ₁)`, `z ∈ ℤ`. -/
theorem base_eq_twist_of_isLinked {Δ₁ Δ₂ : T.Segment.{uV, uF}} (h : Δ₁.IsLinked Δ₂) :
    ∃ z : ℤ, Δ₂.base = Δ₁.base.twist z := by
  obtain ⟨-, -, Ω, hΩ⟩ := h
  have h₁ : Δ₁.base ∈ Ω.support := by rw [hΩ]; exact Or.inl Δ₁.base_mem_support
  have h₂ : Δ₂.base ∈ Ω.support := by rw [hΩ]; exact Or.inr Δ₂.base_mem_support
  obtain ⟨i, -, hi⟩ := h₁
  obtain ⟨j, -, hj⟩ := h₂
  refine ⟨(j : ℤ) - i, ?_⟩
  rw [← hi, ← hj]
  simp only [Segment.member, CuspidalDatum.twist_twist]
  congr 1
  push_cast
  ring

theorem base_eq_twist_neg (Δ : T.Segment.{uV, uF}) (u : ℝ) :
    Δ.base = (Δ.twist u).base.twist (-u) := by
  change Δ.base = (Δ.base.twist u).twist (-u)
  rw [CuspidalDatum.twist_twist, neg_add_cancel, CuspidalDatum.twist_zero]

theorem complexTwistSegment_base_eq (w : ℂ) (Δ : T.Segment.{uV, uF}) (u : ℝ) :
    (complexTwistSegment T w Δ).base =
      (cuspidalComplexTwist T w (Δ.twist u).base).twist (-u) := by
  rw [complexTwistSegment_base, ← cuspidalComplexTwist_twist, ← base_eq_twist_neg]

theorem cuspidalComplexTwist_eq_twist (c : T.CuspidalDatum.{uV, uF}) {a w : ℂ} {x : ℝ}
    (h : a = x + w) :
    cuspidalComplexTwist T a c = (cuspidalComplexTwist T w c).twist x := by
  rw [h, ← cuspidalComplexTwist_add, cuspidalComplexTwist_ofReal]

/-- If `ν^a Δ` and `ν^b Δ'` are linked and the centres `d = ν^u b(Δ)`, `d' = ν^(u') b(Δ')` are
represented by unitarizable supercuspidal representations, then `ν^(i Im(a - b)) d = d'`. -/
theorem cuspidalComplexTwist_eq_of_isLinked (Δ Δ' : T.Segment.{max uF uV, uF}) (u u' : ℝ)
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (hA : (Δ.twist u).base.IsRepresentedBy A)
    (hu : letI := T.topology; IsUnitarizable A.obj.representation)
    (A' : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hA' : (Δ'.twist u').base.IsRepresentedBy A')
    (hu' : letI := T.topology; IsUnitarizable A'.obj.representation) (a b : ℂ)
    (h : (complexTwistSegment T a Δ).IsLinked (complexTwistSegment T b Δ')) :
    cuspidalComplexTwist T (Complex.I * ((a - b).im : ℂ)) (Δ.twist u).base = (Δ'.twist u').base := by
  obtain ⟨z, hz⟩ := base_eq_twist_of_isLinked T h
  rw [complexTwistSegment_base_eq T a Δ u, complexTwistSegment_base_eq T b Δ' u',
    CuspidalDatum.twist_twist] at hz
  set d := (Δ.twist u).base
  set d' := (Δ'.twist u').base
  set v : ℝ := u' + ((z : ℝ) + -u)
  have h1 : cuspidalComplexTwist T b d' = cuspidalComplexTwist T ((v : ℂ) + a) d := by
    have := congrArg (fun c => CuspidalDatum.twist u' c) hz
    simp only [CuspidalDatum.twist_twist, add_neg_cancel, CuspidalDatum.twist_zero] at this
    rw [this, ← cuspidalComplexTwist_ofReal, cuspidalComplexTwist_add]
  have h2 : cuspidalComplexTwist T ((v : ℂ) + (a - b)) d = d' := by
    have := congrArg (cuspidalComplexTwist T (-b)) h1
    rw [cuspidalComplexTwist_add, cuspidalComplexTwist_add, neg_add_cancel,
      cuspidalComplexTwist_zero] at this
    rw [this]
    congr 1
    ring
  have hre := re_eq_zero_of_cuspidalComplexTwist_eq T d d' A hA hu A' hA' hu' h2
  have hw : (v : ℂ) + (a - b) = Complex.I * ((a - b).im : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im] at hre ⊢
      linarith
    · simp
  rw [hw] at h2
  exact h2

/-- Linkage of `ν^a Δ` and `ν^b Δ'` once `ν^(i Im(a - b)) d = d'` for the centres
`d = ν^u b(Δ)`, `d' = ν^(u') b(Δ')`: with `x = Re(a - b)`, both segments lie on the line of
`f = ν^(b + i Im(a - b)) d`, beginning at `ν^(x - u) f` and `ν^(-u') f`. -/
theorem isLinked_complexTwistSegment_iff_of_eq (Δ Δ' : T.Segment.{uV, uF}) (u u' : ℝ)
    (a b : ℂ)
    (hd : cuspidalComplexTwist T (Complex.I * ((a - b).im : ℂ)) (Δ.twist u).base =
      (Δ'.twist u').base)
    (hc : 2 * ((a - b).re - u) + Δ.length < 2 * (-u') + Δ'.length) :
    (complexTwistSegment T a Δ).IsLinked (complexTwistSegment T b Δ') ↔
      ((∃ z : ℤ, -u' - ((a - b).re - u) = z) ∧ (a - b).re - u < -u' ∧
        (a - b).re - u + Δ.length < -u' + Δ'.length ∧ -u' ≤ (a - b).re - u + Δ.length) := by
  have ha : a = ((a - b).re : ℂ) + (b + Complex.I * ((a - b).im : ℂ)) := by
    apply Complex.ext <;> simp
  have h₁ : (complexTwistSegment T a Δ).base =
      (cuspidalComplexTwist T (b + Complex.I * ((a - b).im : ℂ)) (Δ.twist u).base).twist
        ((a - b).re - u) := by
    rw [complexTwistSegment_base_eq T a Δ u, cuspidalComplexTwist_eq_twist T _ ha,
      CuspidalDatum.twist_twist, neg_add_eq_sub]
  have h₂ : (complexTwistSegment T b Δ').base =
      (cuspidalComplexTwist T (b + Complex.I * ((a - b).im : ℂ)) (Δ.twist u).base).twist (-u') := by
    rw [complexTwistSegment_base_eq T b Δ' u', ← hd, cuspidalComplexTwist_add]
  exact segment_isLinked_iff_of_line _ (complexTwistSegment T a Δ) (complexTwistSegment T b Δ')
    h₁ h₂ hc

/-- The arithmetic of MW's condition: for `m = 2t + 1`, `m' = 2t' + 1`, the linkage
conditions on the line become `x - (t + t') ∈ ℤ` and `-(1 + t + t') ≤ x < -|t - t'|`. -/
theorem linkage_arith_iff {m m' : ℕ} {t t' x : ℝ} (ht : (m : ℝ) = 2 * t + 1)
    (ht' : (m' : ℝ) = 2 * t' + 1) :
    ((∃ z : ℤ, -t' - (x - t) = z) ∧ x - t < -t' ∧ x - t + m < -t' + m' ∧ -t' ≤ x - t + m) ↔
      ((∃ z : ℤ, x - (t + t') = z) ∧ -(1 + t + t') ≤ x ∧ x < -|t - t'|) := by
  have habs : x < -|t - t'| ↔ (t - t' < -x ∧ t' - t < -x) := by
    rw [← abs_sub_lt_iff]
    constructor <;> intro h <;> linarith
  rw [habs]
  constructor
  · rintro ⟨⟨z, hz⟩, h1, h2, h3⟩
    refine ⟨⟨-z - m' + 1, ?_⟩, by linarith, by linarith, by linarith⟩
    push_cast
    linarith
  · rintro ⟨⟨z, hz⟩, h1, h2, h3⟩
    refine ⟨⟨-z - m' + 1, ?_⟩, by linarith, by linarith, by linarith⟩
    push_cast
    linarith

/-- MW §I.4, proof of (i), the segment side: for `Re(a - b) < 0`, the twisted segments
`ν^a Δ` and `ν^b Δ'` of two square-integrable blocks with unitarizable supercuspidal centres
`ρ`, `ρ'` are linked exactly when `P` holds for `s₀ = a - b`. -/
theorem isLinked_complexTwistSegment_iff (Δ Δ' : T.Segment.{max uF uV, uF}) (t t' : ℝ)
    (ht : (Δ.length : ℝ) = 2 * t + 1) (ht' : (Δ'.length : ℝ) = 2 * t' + 1)
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (hA : (Δ.twist t).base.IsRepresentedBy A)
    (hu : letI := T.topology; IsUnitarizable A.obj.representation)
    (A' : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hA' : (Δ'.twist t').base.IsRepresentedBy A')
    (hu' : letI := T.topology; IsUnitarizable A'.obj.representation) (a b s₀ : ℂ)
    (hab : a - b = s₀) (hx : s₀.re < 0) :
    (complexTwistSegment T a Δ).IsLinked (complexTwistSegment T b Δ') ↔
      ((∃ h : Δ'.rank = Δ.rank, letI := T.topology
          Nonempty (SmoothRep.twist
            (T.determinantComplexPower Δ.rank (Complex.I * (s₀.im : ℂ)))
            (T.isOpen_ker_determinantComplexPower Δ.rank (Complex.I * (s₀.im : ℂ)))
            A.obj ≅ h ▸ A'.obj)) ∧
        (∃ z : ℤ, s₀.re - (t + t') = z) ∧ -(1 + t + t') ≤ s₀.re ∧
          s₀.re < -|t - t'|) := by
  subst hab
  have hc : 2 * ((a - b).re - t) + Δ.length < 2 * (-t') + Δ'.length := by
    rw [ht, ht']
    linarith
  have hrep := cuspidalDatum_eq_iff_of_isRepresentedBy T
    (cuspidalComplexTwist T (Complex.I * ((a - b).im : ℂ)) (Δ.twist t).base) (Δ'.twist t').base
    _ (isRepresentedBy_cuspidalComplexTwist T (Δ.twist t).base A hA _) A' hA'
  constructor
  · intro h
    have hd := cuspidalComplexTwist_eq_of_isLinked T Δ Δ' t t' A hA hu A' hA' hu' a b h
    rw [isLinked_complexTwistSegment_iff_of_eq T Δ Δ' t t' a b hd hc, linkage_arith_iff ht ht']
      at h
    exact ⟨hrep.mp hd, h⟩
  · rintro ⟨hρ, h⟩
    have hd := hrep.mpr hρ
    rw [isLinked_complexTwistSegment_iff_of_eq T Δ Δ' t t' a b hd hc, linkage_arith_iff ht ht']
    exact h

end PairLinkage

section ProductIrreducibility

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

set_option backward.isDefEq.respectTransparency.types true in
/-- Zelevinsky's criterion for twisted segment heads: if each block `π_i` is the irreducible
head of the segment `Δ_i`, then `I(π, s)` is irreducible exactly when no two of the twisted
segments `ν^(s_i) Δ_i` are linked. -/
theorem induced_isIrreducible_iff_not_isLinked {N : ℕ} (hN : 0 < N) (B : BlockShape N)
    (π : Blocks.{uF, max uF uV} T B)
    (Δ : Fin B.length → T.Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = B.size i)
    (hh : ∀ i, T.IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i)) (s : Fin B.length → ℂ) :
    letI := T.topology
    (induced T B π s).representation.IsIrreducible ↔
      ∀ i j, ¬ (complexTwistSegment T (s i) (Δ i)).IsLinked
        (complexTwistSegment T (s j) (Δ j)) := by
  let := T.topology
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rcases B with ⟨r, size, positive, sum_eq⟩
  dsimp at Δ hΔ π hh s ⊢
  have he : (fun i => (Δ i).degree) = size := funext hΔ
  subst he
  let d : T.SegmentProductDatum.{max uF uV, uF} (M + 1) :=
    { length := r
      segments := fun i => complexTwistSegment T (s i) (Δ i)
      degree_sum := sum_eq
      blocks := twistedBlocks T ⟨r, fun i => (Δ i).degree, positive, sum_eq⟩ π s }
  have hd : d.HasSegmentHeads := fun i =>
    isSegmentHead_complexTwistSegment T (Δ i) (π i) (hh i) (s i)
  have hiff := segmentHeadProductIrreducibility.{uF, max uF uV} F T M d hd
  have e : d.induced ≅ induced T ⟨r, fun i => (Δ i).degree, positive, sum_eq⟩ π s := Iso.refl _
  rw [← Weil.IsomorphismInvariance.irreducible_iff (SmoothRep.equivOfIso e), hiff]
  constructor
  · intro h i j
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h A hA A' hA'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA'
    exact h i j

/-- Zelevinsky's criterion for two twisted segment heads, indexed by `k` and `l`. -/
theorem induced_isIrreducible_iff_not_isLinked_pair {N : ℕ} (hN : 0 < N) (B : BlockShape N)
    (π : Blocks.{uF, max uF uV} T B)
    (Δ : Fin B.length → T.Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = B.size i)
    (hh : ∀ i, T.IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i)) (s : Fin B.length → ℂ)
    {k l : Fin B.length} (hkl : ∀ m, m = k ∨ m = l) :
    letI := T.topology
    (induced T B π s).representation.IsIrreducible ↔
      ¬ (complexTwistSegment T (s k) (Δ k)).IsLinked (complexTwistSegment T (s l) (Δ l)) := by
  rw [induced_isIrreducible_iff_not_isLinked T hN B π Δ hΔ hh s]
  constructor
  · exact fun h => h k l
  · intro h i j
    rcases hkl i with rfl | rfl <;> rcases hkl j with rfl | rfl
    · exact Segment.not_isLinked_self _
    · exact h
    · exact fun h' => h h'.symm
    · exact Segment.not_isLinked_self _

end ProductIrreducibility

/-- The target of a surjective intertwining map whose range is irreducible is irreducible. -/
theorem isIrreducible_of_surjective_of_isIrreducible_range {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (A : ρ.IntertwiningMap σ)
    (hA : Function.Surjective A) (h : Representation.IsIrreducible A.range.toRepresentation) :
    Representation.IsIrreducible σ := by
  let ι : Representation.IntertwiningMap A.range.toRepresentation σ :=
    { toLinearMap := A.range.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  have hb : Function.Bijective ι := by
    refine ⟨Subtype.val_injective, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := hA w
    exact ⟨⟨A v, v, rfl⟩, rfl⟩
  exact (Weil.IsomorphismInvariance.irreducible_iff (ι.ofBijective hb)).mp h

end Langlands.NormalizedIntertwining
