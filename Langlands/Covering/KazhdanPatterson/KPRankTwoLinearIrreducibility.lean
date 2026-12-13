import Langlands.Covering.KazhdanPatterson.KPRankTwoNonexceptional
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.Classification.UnlinkedSegmentSocleProductIrreducibleProof
import Langlands.Representation.Classification.SingletonSegmentSocle
import Langlands.Representation.Classification.CuspidalScalarNorm

/-! # Irreducibility of nonexceptional ordinary rank-two principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear PadicField.TopologicalData Classification

section Segments

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{0} p} {T : E.TopologicalData}

private theorem singleton_support (ρ : T.CuspidalDatum.{0,0}) :
    (T.singletonSegment ρ).support = {ρ} := by
  ext τ
  constructor
  · rintro ⟨i, hi, rfl⟩
    have he : i = 0 := by change i < 1 at hi; omega
    rw [he, Segment.member_zero]
    rfl
  · rintro rfl
    exact Segment.base_mem_support _

/-- Linkage of two singleton segments forces a single absolute-value twist. -/
theorem singleton_linked_twist {ρ τ : T.CuspidalDatum.{0,0}}
    (h : (T.singletonSegment ρ).IsLinked (T.singletonSegment τ)) :
    ρ.twist 1 = τ ∨ τ.twist 1 = ρ := by
  obtain ⟨ha, _, Δ, hΔ⟩ := h
  rw [singleton_support, singleton_support] at hΔ ha
  have hne : ρ ≠ τ := fun he => ha (he ▸ Set.Subset.rfl)
  have hmem {σ : T.CuspidalDatum.{0,0}} : σ ∈ Δ.support ↔ σ = ρ ∨ σ = τ := by
    rw [hΔ]; rfl
  have hlen : 1 < Δ.length := by
    by_contra! hle
    obtain ⟨i, hi, hi'⟩ := hmem.mpr (Or.inl (rfl : ρ = ρ))
    obtain ⟨j, hj, hj'⟩ := hmem.mpr (Or.inr (rfl : τ = τ))
    exact hne (hi'.symm.trans ((congrArg Δ.member (show i = j by omega)).trans hj'))
  have h1 := hmem.mp (Δ.member_mem_support hlen)
  rw [Segment.member, Nat.cast_one] at h1
  have hs : Δ.base.twist 1 ≠ Δ.base := by
    intro he
    have hl := Δ.base.strictAnti_scalarUniformizerNorm_twist (by norm_num : (0 : ℝ) < 1)
    dsimp only at hl
    rw [he, CuspidalDatum.twist_zero] at hl
    exact lt_irrefl _ hl
  rcases hmem.mp Δ.base_mem_support with rfl | rfl
  · exact Or.inl (h1.resolve_left hs)
  · exact Or.inr (h1.resolve_right hs)

private theorem scalar_twist (ρ : T.CuspidalDatum.{0,0}) :
    (ρ.twist 1).scalarCharacter =
      ρ.scalarCharacter * (T.determinantPowerCharacter ρ.rank 1).comp GeneralLinear.scalar := by
  let := T.topology
  let A := ρ.representative
  let At := SupercuspidalRep.twist (T.determinantPowerCharacter ρ.rank 1)
    (T.isOpen_ker_determinantPowerCharacter ρ.rank 1)
    (T.ker_determinant_le_ker_determinantPowerCharacter ρ.rank 1) A
  have hAt : (ρ.twist 1).IsRepresentedBy At := by
    change At.isoClass = T.supercuspidalClassRealPowerTwist ρ.rank 1 ρ.cls
    rw [← ρ.isRepresentedBy_representative]
    rfl
  exact (ρ.twist 1).scalarCharacter_eq_of_isRepresentedBy At hAt _
    (hasScalarCharacter_twist _ ρ.scalarCharacter_acts)

end Segments

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (χ : Fin 2 → Fˣ →* ℂˣ) (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))

include ho in
private theorem line_admissible (i : Fin 2) : IsAdmissible (rankTwoLines χ i) := by
  apply JacquetLanglands.isAdmissible_of_finiteDimensional
  intro v
  have hopen : IsOpen (((χ i).comp (determinant (n := 1))).ker : Set (GeneralLinear 1 F)) :=
    (ho i).preimage Matrix.GeneralLinearGroup.continuous_det
  refine ⟨⟨_, hopen⟩, ?_⟩
  intro k
  change (χ i (determinant k.val) : ℂ) • v = v
  rw [show χ i (determinant k.val) = 1 from k.property, Units.val_one, one_smul]

/-- The supercuspidal object on a character line of the diagonal torus. -/
def rankTwoLineObject (i : Fin 2) : SupercuspidalRep.{0,0} (F := F) (n := 1) := by
  have ha := line_admissible χ ho i
  refine ⟨SmoothRep.of (rankTwoLines χ i) ha.1, ?_, ha, ?_⟩
  · exact (rankTwoLines χ i).isIrreducible_of_complex_finrank_eq_one (Module.finrank_self ℂ)
  · intro B hB g
    exfalso
    apply hB
    apply top_unique
    intro a _
    rw [B.mem_parabolic_iff]
    intro i j x y hij
    have := B.length_le
    omega

variable [CharZero F]

local notation "T₀" => CharZeroLocalField.topologicalData F

/-- The cuspidal class of a character line, in the characteristic-zero realization. -/
def rankTwoLineDatum (i : Fin 2) : (T₀).CuspidalDatum.{0,0} :=
  ⟨1, Nat.one_pos, (rankTwoLineObject χ ho i).isoClass⟩

theorem rankTwoLineDatum_scalar (i : Fin 2) :
    (rankTwoLineDatum χ ho i).scalarCharacter = χ i := by
  have hsc : HasScalarCharacter (rankTwoLines χ i) scalar (χ i) := by
    intro a v
    change (χ i (determinant (scalar a : GeneralLinear 1 F)) : ℂ) • v = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  exact (rankTwoLineDatum χ ho i).scalarCharacter_eq_of_isRepresentedBy
    (rankTwoLineObject (F := F) χ ho i) (by rfl) (χ i) hsc

theorem rankTwoLineDatum_twist (i : Fin 2) :
    ((rankTwoLineDatum χ ho i).twist 1).scalarCharacter = χ i * kpAbsoluteValueCharacter F := by
  rw [scalar_twist, rankTwoLineDatum_scalar]
  apply congrArg (χ i * ·)
  ext z
  change (realPowerCharacter ((T₀).determinantNorm 1) 1 (scalar z) : ℂ) = _
  rw [coe_realPowerCharacter, (T₀).determinantNorm_scalar, pow_one, Real.rpow_one]
  exact congrArg Complex.ofReal ((T₀).residueNormalizedAbsoluteValue_eq_normalizedAbs z).symm

private theorem div_aux {G : Type} [CommGroup G] {a b c : G} (h : a * b = c) :
    a / c = b⁻¹ ∧ c / a = b := by
  subst c
  constructor
  · rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  · exact mul_div_cancel_left _ _

private theorem line_not_twist (hg : IsRankTwoNonexceptional χ) (i j : Fin 2) :
    (rankTwoLineDatum χ ho i).twist 1 ≠ rankTwoLineDatum χ ho j := by
  intro h
  by_cases he : i = j
  · subst j
    have hl := (rankTwoLineDatum χ ho i).strictAnti_scalarUniformizerNorm_twist
      (by norm_num : (0 : ℝ) < 1)
    dsimp only at hl
    rw [h, CuspidalDatum.twist_zero] at hl
    exact lt_irrefl _ hl
  have hw := congrArg CuspidalDatum.scalarCharacter h
  rw [rankTwoLineDatum_twist, rankTwoLineDatum_scalar] at hw
  change χ i * kpAbsoluteValueCharacter F = χ j at hw
  fin_cases i <;> fin_cases j
  · exact he rfl
  · apply hg.2
    change χ 0 * kpAbsoluteValueCharacter F = χ 1 at hw
    exact (div_aux (G := Fˣ →* ℂˣ) hw).1
  · apply hg.1
    change χ 1 * kpAbsoluteValueCharacter F = χ 0 at hw
    exact (div_aux (G := Fˣ →* ℂˣ) hw).2
  · exact he rfl

set_option maxHeartbeats 3000000 in
/-- The nonexceptional ratio condition suffices for ordinary irreducibility. -/
theorem rankTwoLinearPrincipal_irreducible (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
    (hg : IsRankTwoNonexceptional χ) : (rankTwoLinearPrincipal χ).IsIrreducible := by
  let ρ := rankTwoLineDatum χ ho
  have h : ∑ i, (ρ i).rank = 2 := by rw [Fin.sum_univ_two]; rfl
  let A := rankTwoLineObject χ ho
  let d := SegmentProductDatum.ofCuspidals (T₀) ρ h A
  have hs : d.HasSegmentSocles :=
    SegmentProductDatum.ofCuspidals_hasSegmentSocles (T₀) ρ h A (fun _ => rfl)
  have hu : d.multisegment.IsUnlinked := by
    intro Δ hΔ Γ hΓ hl
    simp only [SegmentProductDatum.multisegment, Multiset.mem_coe, List.mem_ofFn] at hΔ hΓ
    obtain ⟨i, rfl⟩ := hΔ
    obtain ⟨j, rfl⟩ := hΓ
    exact (singleton_linked_twist (ρ := ρ i) (τ := ρ j) hl).elim
      (line_not_twist χ ho hg i j) (line_not_twist χ ho hg j i)
  have hir := unlinkedSegmentSocleProductIrreducible (CharZeroLocalField.padicField F) (T₀) 1 d hs hu
  have he := SegmentProductDatum.ofCuspidalsInducedIso (T₀) ρ h A
  let : TopologicalSpace (CharZeroLocalField.padicField F).Carrier := (T₀).topology
  have hp := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv (SmoothRep.equivOfIso he)).mp hir
  exact hp

end Langlands.KazhdanPatterson
